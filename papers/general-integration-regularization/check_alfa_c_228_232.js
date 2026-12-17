"use strict";
// PR 241. Run with Node.js. Optional arguments: r numerator denominator.
(()=>{
// Each row gives r, m, left numerator and denominator, right numerator and denominator.
const rows=[
    [2,0,40391,195025,195025,941664],
    [2,1,68356,731587,55323,592100],
    [2,2,30757,712175,41132,952407],
    [2,3,3076,151365,17693,870644],
    [2,4,7679,792602,2841,293239],
    [2,5,1007,215872,3993,855985],
    [2,6,2050,905711,1191,526196],
    [2,7,1027,929386,503,455191],
    [2,8,437,805945,127,234222],
    [2,9,266,995585,5,18714],
    [2,10,35,264907,118,893115],
    [2,11,64,976589,5,76296],
    [2,12,31,951163,3,92048],
    [2,13,14,861751,11,677090],
    [2,14,7,862642,2,246469],
    [2,15,3,738839,2,492559],
    [2,16,1,491389,2,982777],
    [2,17,1,979026,1,979025],
    [2,18,0,1,1,1000000],
    [3,0,101552,773887,47567,362489],
    [3,1,12847,223480,47565,827417],
    [3,2,23456,900833,3329,127851],
    [3,3,5684,471057,6789,562633],
    [3,4,5504,968483,523,92027],
    [3,5,1371,506090,1895,699519],
    [3,6,1085,832488,237,181843],
    [3,7,573,907133,302,478105],
    [3,8,104,337695,223,724096],
    [3,9,1,6627,150,994049],
    [3,10,37,498350,49,659977],
    [3,11,13,354607,24,654659],
    [3,12,17,936248,5,275367],
    [3,13,8,887173,5,554483],
    [3,14,3,668336,2,445557],
    [3,15,2,893213,1,446606],
    [3,16,1,893657,1,893656],
    [3,17,0,1,1,1000000],
    [4,0,547,5692,96033,999305],
    [4,1,30064,724613,12477,300725],
    [4,2,16794,902329,12469,669950],
    [4,3,4069,475125,5773,674096],
    [4,4,3349,834894,1059,264005],
    [4,5,286,150247,1831,961896],
    [4,6,483,529378,628,688301],
    [4,7,332,753185,305,691932],
    [4,8,201,937825,49,228624],
    [4,9,88,839983,23,219541],
    [4,10,39,758197,19,369378],
    [4,11,13,512796,19,749471],
    [4,12,12,957301,1,79775],
    [4,13,6,965275,1,160879],
    [4,14,2,647261,3,970891],
    [4,15,1,649595,1,649594],
    [4,16,0,1,1,1000000],
    [5,0,74533,982984,35201,464251],
    [5,1,3931,121135,31226,962239],
    [5,2,253,17478,14409,995417],
    [5,3,2927,441241,4132,622893],
    [5,4,2854,921443,1123,362572],
    [5,5,647,441304,867,591361],
    [5,6,425,606046,531,757201],
    [5,7,241,712591,110,325249],
    [5,8,94,572487,101,615119],
    [5,9,61,761019,43,536456],
    [5,10,39,992101,37,941224],
    [5,11,15,775006,16,826673],
    [5,12,3,313756,7,732097],
    [5,13,3,633250,4,844333],
    [5,14,1,424933,2,849865],
    [5,15,1,853494,1,853493],
    [5,16,0,1,1,1000000]
];
// An integer interval [lo,hi] represents [lo/S,hi/S]. Products in det
// deliberately keep all p powers of S. No floating point is used in signs.
function ok(b, s="check failed") { if (!b) throw new Error(s); }
const neg = a => [-a[1],-a[0]];
const plus = (a,b) => [a[0]+b[0],a[1]+b[1]];
const times = (a,c) => c<0n ? [a[1]*c,a[0]*c] : [a[0]*c,a[1]*c];
function down(a,b) { return a<0n ? (a-b+1n)/b : a/b; }
function div(a,b) {
    if (b<0n) return div(neg(a),-b);
    return [down(a[0],b),-down(-a[1],b)];
}
function product(a,b) {
    const x=a[0]*b[0],y=a[1]*b[1],z=a[0]*b[1],w=a[1]*b[0];
    const l=x<y?x:y, h=x>y?x:y, l2=z<w?z:w,h2=z>w?z:w;
    return [l<l2?l:l2,h>h2?h:h2];
}
function det(A) {
    if (A.length===1) return A[0][0];
    let d=[0n,0n];
    for (let j=0;j<A.length;j++) {
        const co=det(A.slice(1).map(row=>row.slice(0,j).concat(row.slice(j+1))));
        const term=product(A[0][j],co);
        d=plus(d,j%2?neg(term):term);
    }
    return d;
}
function calculator(P,bits) {
    const shift=BigInt(bits), S=1n<<shift, I=[S,S], target=1n<<BigInt(P);
    ok(bits>P+10);
    // exp(n/d) from a positive series, upper tail <= twice last term.
    function posExp(n,d) {
        ok(n>=0n && d>0n);
        if (!n) return I;
        let term=I,total=I;
        for (let k=1n;;k++) {
            term=div(times(term,n),d*k);
            total=plus(total,term);
            if ((k+1n)*d>=2n*n && term[1]<=4n)
                return [total[0],total[1]+2n*term[1]];
        }
    }
    function inv(a) { return [S*S/a[1],(S*S+a[0]-1n)/a[0]]; }
    const eb=[];
    function calc(r,m,num,den) {
        const N=BigInt(r), X=2n*N-3n, a=BigInt(num), b=BigInt(den);
        ok(a>0n && b>0n);
        const vals={};
        if (m>0) {
            // B=j/8. The search uses only integer comparisons.
            let j=0, z;
            do {
                ++j;
                if (!eb[j]) eb[j]=posExp(BigInt(j),8n);
                z=div(times(eb[j],a),b);
            } while(z[0]<2n*BigInt(P)*S);
            const U=(z[1]+S-1n)/S, J=BigInt(j), steps=[];
            let pb=1n, qb=1n;
            for(let k=1;k<=m;k++) {
                pb*=J; qb*=8n*BigInt(k); steps.push([pb,qb]);
                vals[k]=[0n,0n];
            }
            let V=I, W=inv(posExp(N*J,8n)), tail=U, fac=1n;
            for (let l=0n;;l++) {
                const d=l-N, c=(l%2n?-1n:1n)*(X-2n*l);
                let moment;
                for(let k=0;k<m;k++) {
                    if (!d) {
                        moment=div(times(V,steps[k][0]),steps[k][1]);
                    } else if (!k) {
                        moment=div(plus(W,neg(V)),d);
                    } else {
                        const atB=div(times(W,steps[k-1][0]),steps[k-1][1]);
                        moment=div(plus(atB,neg(moment)),d);
                    }
                    vals[k+1]=plus(vals[k+1],times(moment,c));
                }
                if(l>=4n*U && (X+2n*l+2n)*tail*target<=2n*fac) break;
                V=div(times(V,a),b*(l+1n));
                W=div([W[0]*z[0],W[1]*z[1]],S*(l+1n));
                tail*=U; fac*=l+2n;
            }
            for(let k=1;k<=m;k++) {
                const err=div([2n*S,(X+6n)*S],2n*target*N**BigInt(k));
                vals[k]=plus(div(vals[k],2n),[-err[1],err[1]]);
            }
        }
        // 2Q_0=X+2s and 2Q_{k+1}=(N+s-D)2Q_k.
        let coeff=[X,2n];
        const e=inv(posExp(a,b));
        for(let l=0;l<=2*r-2-m;l++) {
            let val=[0n,0n];
            for(let i=coeff.length-1;i>=0;i--)
                val=plus(div(times(val,a),b),times(e,coeff[i]));
            vals[-l]=div(val,2n);
            coeff=coeff.concat([0n]).map((v,i)=>(N-BigInt(i))*v+(i?coeff[i-1]:0n));
        }
        const idx=Array.from({length:r},(_,i)=>i);
        const D=det(idx.map(i=>idx.map(j=>vals[m-i-j])));
        const T=(r*(r-1)/2)%2 ? neg(D) : D;
        return T[0]>0n ? 1 : T[1]<0n ? -1 : 0;
    }
    return calc;
}

// Independent checks on the reductions. These are not oracle calls.
function checkFormal() {
    // At level j, the factorial-normalized coefficient in V_j is (-a)^n/n^j.
    let tests=0;
    for(let n=1n;n<=18n;n++) for(let a=1n;a<=5n;a++) for(let j=1n;j<=6n;j++){
        const num=(-a)**n, den=n**j;
        ok(n*num*(n**(j-1n))===num*den);
        // z d/dz on (-1)^j V_j yields the negative previous coefficient.
        ok((-1n)**j*n*num*(n**(j-1n))===-((-1n)**(j-1n))*num*den);
        tests++;
    }
    return tests;
}
function multiply(A,B) {
    const C=Array(A.length+B.length-1).fill(0n);
    A.forEach((v,i)=>B.forEach((w,j)=>C[i+j]+=v*w));
    return C;
}
function trim(P) {
    while(P.length && P.at(-1)===0n) P.pop();
    return P;
}
function gcd(a,b){while(b) [a,b]=[b,a%b];return a<0n?-a:a;}
function primitive(A) {
    const d=A.reduce(gcd,0n);
    return d===0n?[]:A.map(x=>x/(A.at(-1)<0n?-d:d));
}
function gcdPoly(A,B) {
    while(B.length) {
        while(A.length>=B.length) {
            const k=A.length-B.length, top=A.at(-1);
            A=trim(A.map((x,i)=>x*B.at(-1)-(i>=k?top*B[i-k]:0n)));
            A=primitive(A);
        }
        [A,B]=[B,A];
    }
    return primitive(A);
}
function quotient(A,B) {
    ok(B.at(-1)===1n);
    const Q=Array(A.length-B.length+1).fill(0n);
    A=A.slice();
    while(A.length>=B.length) {
        const k=A.length-B.length, top=A.at(-1);
        Q[k]=top;
        for(let i=0;i<B.length;i++) A[i+k]-=top*B[i];
        trim(A);
    }
    ok(A.length===0);return Q;
}
function signature(A) {
    let count=0;
    while(A.length){
        let j=A.findIndex((row,i)=>row[i]!==0n);
        if(j<0){
            j=A.findIndex(row=>row.some(v=>v!==0n));
            if(j<0)break;
            const k=A[j].findIndex(x=>x!==0n);
            A[j]=A[j].map((x,i)=>x+A[k][i]);
            for(const row of A)row[j]+=row[k];
        }
        const pivot=A[j][j], sign=pivot>0n?1n:-1n;
        ok(pivot!==0n);
        count+=Number(sign);
        const ids=A.map((_,i)=>i).filter(i=>i!==j);
        A=ids.map(i=>ids.map(k=>sign*(pivot*A[i][k]-A[i][j]*A[j][k])));
        const d=A.flat().reduce(gcd,0n);
        if(d>1n) A=A.map(row=>row.map(x=>x/d));
    }
    return count;
}
function newtonSums(P) {
    const n=P.length-1, s=[BigInt(n)];
    for(let l=1;l<=2*n;l++){
        let v=l<=n?BigInt(l)*P[n-l]:0n;
        for(let j=1;j<=n && j<l;j++) v+=P[n-j]*s[l-j];
        s.push(-v);
    }
    return s;
}
function positive(H) {
    const s=newtonSums(H), ids=H.slice(1).map((_,i)=>i);
    return (signature(ids.map(i=>ids.map(j=>s[i+j+1])))+
            signature(ids.map(i=>ids.map(j=>s[i+j+2]))))/2;
}
function checkHermite(){
    let tests=0;
    for(let a=0;a<=4;a++)for(let b=0;b<=4;b++)for(let c=0;c<=2;c++)
    for(let d=0;d<=2;d++)for(let e=0;e<=2;e++){
        let P=[1n];
        for(const [poly,n] of [[[-2n,1n],a],[[-5n,1n],b],[[0n,1n],c],
                               [[3n,1n],d],[[2n,2n,1n],e]])
            for(let j=0;j<n;j++) P=multiply(P,poly);
        let prior=99, odd=0;
        for(let k=1;P.length>1;k++){
            const G=gcdPoly(P,P.slice(1).map((v,i)=>v*BigInt(i+1)));
            const n=positive(quotient(P,G));
            ok(n===Number(k<=a)+Number(k<=b) && n<=prior);
            odd+=(k%2?1:-1)*n;
            prior=n;P=G;
        }
        ok(odd===a%2+b%2);
        tests++;
    }
    return tests;
}
function checkMellin(){
    // Apply P(D)^2 directly to e^(-r z) h(exp(z)); all subtractions vanish.
    let worst=0, tests=0;
    for(let r=2;r<=7;r++){
        const lambda=1.5, x=r-lambda, gamma=.57721566490153286;
        let b0=-gamma-2*Math.log(2), derivative=Math.sqrt(Math.PI), poly=[x,1];
        for(let d=2;d<=r;d++){
            b0-=1/(d-lambda);
            derivative*=lambda-d;
            for(let j=0;j<2;j++)
                poly=poly.concat(0).map((c,i)=>(i+d-r)*c-(i?poly[i-1]:0));
        }
        for(let i=0;i<r-1;i++) ok(poly[i]===0);
        for(let b of [lambda*b0-1,lambda*b0+1]){
            const n=150000, U=(n-b)/lambda;
            let sum=0;
            const pieces=16384, step=108/pieces;
            for(let j=0;j<=pieces;j++){
                const z=-102+j*step, y=Math.exp(z);
                let coeff=0;
                for(let l=poly.length-1;l>=r-1;l--)coeff=coeff*y+poly[l];
                const term=Math.exp(n*Math.log1p(z/U)-z-y)*coeff;
                sum+=(j===0||j===pieces?1:j%2?4:2)*term;
            }
            const val=U*sum*step/(3*derivative), pred=b-lambda*b0;
            worst=Math.max(worst,Math.abs(val-pred));
            ok(val*pred>0 && Math.abs(val-pred)<.015);
            tests++;
        }
    }
    return {tests,worst};
}
function checkLocal(){
    let tests=0;
    for(let B of [.03,.5,1,6,40]){
        const h=1e-6/Math.max(1,B), rho=B*h, tau=2/h;
        ok(80*rho*(h+rho*rho)<h && 20*Math.pow(h,6)<rho*rho);
        for(let i=0;i<=120;i++) {
            const d=(i/60-1)*Math.PI/3, phi=Math.PI+d;
            for(let w of [rho,3*rho])for(let u of [h*rho,3*h*rho]){
                const beta=2*rho;
                function A(n){
                    let a=Math.cos(phi),b=Math.sin(phi);
                    for(let j=0;j<n;j++) [a,b]=[-u*a+w*b,-w*a-u*b];
                    return 2*a+(1-beta*beta)*Math.pow(-2*u,n);
                }
                ok(A(2)>.5*rho*rho);
                for(let sign of [1,-1]){
                    const V=j=>A(2+j)+sign*2*A(3+j)/tau+A(4+j)/(tau*tau);
                    ok(V(0)>.25*rho*rho && Math.abs(V(1))<512*rho**3);
                }
                tests++;
            }
        }
    }
    return tests;
}
// Check adjacent fractions with exact signs, then permit lookup by integers.
function verify(rows) {
    const calc=calculator(272,2496);
    let count=0;
    const maximum=[];
    for(const r of [2,3,4,5]){
        const data=rows.filter(row=>row[0]===r);
        ok(data.length>=2);
        for(let i=0;i<data.length;i++) {
            const [,m,A,Q,C,D]=data[i];
            ok(m===i && [A,Q,C,D].every(Number.isSafeInteger));
            const a=BigInt(A),q=BigInt(Q),c=BigInt(C),d=BigInt(D);
            ok(a>=0n && q>0n && c>0n && d>0n && c<=d && a<=q);
            ok(q<=1000000n && d<=1000000n && q+d>1000000n && c*q-a*d===1n);
            if(i===data.length-1)ok(a===0n && q===1n && c===1n && d===1000000n);
            else {
                ok(a>0n && calc(r,m,a,q)===-1,"left "+[r,m]);
                count++;
            }
            ok(calc(r,m,c,d)===1,"right "+[r,m]);
            count++;
        }
        maximum.push(data.length-1);
    }
    const H=1000000;
    const phi=Uint32Array.from({length:H+1},(_,i)=>i);
    for(let i=2;i<=H;i++) if(phi[i]===i)
        for(let j=i;j<=H;j+=i) phi[j]-=phi[j]/i;
    const distinct=2*phi.reduce((a,b)=>a+b,0)-1;
    return {rows:rows.length,signs:count,maximum,distinct};
}
function minimum(rows,r,a,b) {
    ok([2,3,4,5].includes(r));
    a=BigInt(a);b=BigInt(b);
    ok(a>0n && b>0n && b/gcd(a,b)<=1000000n);
    for(const [j,m,A,Q,C,D] of rows){
        if(j!==r) continue;
        if(a*BigInt(D)>=b*BigInt(C))return m;
        ok(a*BigInt(Q)<=b*BigInt(A),"fraction in a certified gap");
    }
    throw new Error("no upper level");
}
function run(rows) {
    const result=verify(rows);
    const examples=[[2,1,4,0],[2,1,8,1],[2,1,64,4],[2,1,5000,10],
        [3,1,9,1],[3,1,300,5],[3,1,10000,10],[4,1,400,5],
        [4,1,15000,10],[5,1,500,5]];
    for (const [r,a,b,m] of examples)ok(minimum(rows,r,a,b)===m);
    const extra=calculator(272,2496);
    ok(extra(2,19,1,5000000)===-1 && extra(2,20,1,5000000)===1);
    Object.assign(result,{examples:11,formal:checkFormal(),hermite:checkHermite(),
                          mellin:checkMellin(),local:checkLocal()});
    if(typeof process!=="undefined" && process.argv.length===5)
        result.minimum=minimum(rows,Number(process.argv[2]),process.argv[3],process.argv[4]);
    return result;
}
const result=run(rows);
if (typeof console!=="undefined")console.log(JSON.stringify(result));
return result;
})();
