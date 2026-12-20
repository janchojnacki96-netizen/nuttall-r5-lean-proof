# Dualna regularizacja Gaussa III — pełne jądro Riemanna, ogon spektralny i D(n,r)

Projekt Zrozumienie · 20 XII 2026 · kontynuacja [noty I](README.md) i [noty II](CRITICAL_LIMIT.md), PR #245.

**Status.** Rozliczamy certyfikaty fazy skalarnej dla pierwszych rzeczywistych biegunów Riemanna, mechanizm izolowania nieskończonego ogona oraz algebraiczne kryterium dodatniości D(n,r). Przedstawiamy projekt obu granic dla deformacji kwadratowej pełnego jądra. Nie traktujemy ponownego przebiegu skryptów jako dowodu jednostajnej asymptotyki macierzowej. W szczególności wynik 3.05379749698 pozostaje docelowym twierdzeniem wymagającym audytu, a nie bezwarunkowo ustaloną granicą. Nie uzyskano w tej nocie nowego nieograniczonego obszaru D(n,r) ani dowodu RH.

## 1. Normalizacja i dane wejściowe

Niech
\[
F(s)=\frac{\xi(1/2+\sqrt{s}/2)}{\xi(1/2)},\qquad L(s)=1/F(s).
\]
F jest całkowita dzięki równaniu funkcyjnemu xi. Niech f oznacza gęstość dualną o transformacie Laplace'a L. W tej normalizacji rzeczywiste bieguny L są w punktach -4 gamma_j². Wygodnie skalować przez a_1=4 gamma_1²:
\[
\widehat f(t)=a_1^{-1} f(t/a_1),\qquad \widehat L(s)=L(a_1 s).
\]
Parametr biegunowy z w rozwinięciu exp(-zt) wynosi wtedy 1 dla pierwszego zera oraz gamma_j²/gamma_1² dla pozostałych zer na prostej. Dodatnia zmiana skali argumentu i dodatni mnożnik nie zmieniają minimalnego poziomu całkowania, również po podstawieniu t².

Źródła:
- D. Platt, T. Trudgian, *The Riemann hypothesis is true up to 3·10^12*, Bull. London Math. Soc. 53 (2021), 792–797, [DOI 10.1112/blms.12460](https://doi.org/10.1112/blms.12460), [arXiv:2004.09765](https://arxiv.org/abs/2004.09765). Wszystkie zera do tej wysokości są na prostej i proste. To wejście skończone, nie RH.
- [FLINT: Zeros of the Riemann zeta function](https://flintlib.org/doc/acb_dirichlet/zeta-zeros.html), przykład izolacji pierwszych trzech zer do 128 bitów. Skrypty używają przedziałów dziesiętnych rozszerzonych na zewnątrz; nie przeprowadzają nowego dowodu izolacji tych zer.

\[
\lambda=(\gamma_2/\gamma_1)^2=2.21194826822349489249609716\ldots,\quad
\lambda_3=(\gamma_3/\gamma_1)^2=3.13099540926080293359111456\ldots .
\]
Pierwsze dwa bieguny są proste. Jeśli c_j=Res_{s=-lambda_j} Lhat(s), to c_1>0, c_2<0: F(a_1 s) jest rzeczywista na osi, dodatnia przy 0 i zmienia znak w kolejnych prostych zerach. Nie zakładamy analogicznego położenia wszystkich dalszych biegunów.

## 2. Wspólny kontur dla dalszych rzeczywistych biegunów

W modelu z dwiema intensywnościami 1,lambda po deformacji t²,
\[
V(w)=\kappa\log w-w²+2\tau w,\quad
\kappa=m/p,\quad \tau=t/\sqrt p.
\]
Jak w nocie II: u=a-tau, R=sqrt(a²+b²), 2uR=kappa, b²=2-kappa+2au, T(w)=sqrt((w-a)²+b²), prawa gałąź. Faza referencyjna spełnia phi'=2(1+u/w)T, phi(a+ib)=0. Każda gaussowska intensywność z wnosi fazę
\[
S_z(w)=\varphi(w)-(1-1/z)w².
\]
To wynika z dokładnej transformaty bilateralnej sqrt(pi/z) exp(w_raw²/(4z)), dla Re z>0, z główną gałęzią sqrt(z). Skalowanie w_raw=2 sqrt(p) w daje wskazany wykładnik. Prefaktor z^{-1/2} pozostaje w mierze perturbacji.

Na starym zewnętrznym pionie przy modelowej parze 1,2 i y=1.2 trzecia intensywność ma dodatnią fazę: przedział [0.00833177,0.00833301]. Zatem samo większe z nie gwarantuje mniejszego zaburzenia na dowolnym konturze.

Naprawa: pion X=1.2 do y0=0.6, łącznik do x=Re w_*, pion x do y=x, następnie przekątna w=y(1+i), dolna połowa sprzężona. Na części przed przekątną Re(w²)>=0, więc dla rzeczywistych z>=B mamy Re S_z<=Re S_B. Na przekątnej Re S_z=Re phi dla wszystkich rzeczywistych z. Dalszy skończony odcinek przekątnej można połączyć z dalekim pionem, unikając w ten sposób jakiejkolwiek granicznej deformacji na nieskończoności.

### Monotoniczność przekątnej

Niech w=y(1+i), y>a, d=y-a, T=U+iW, U,W>0. Wtedy UW=dy i
\[
(U²-d²)(U²+y²)=b²U²,\quad
\frac d{dy}\Re\varphi(w)=2[(1+u/y)U-W].
\]
Wielomian X²+(y²-d²-b²)X-d²y² ma dokładnie jeden dodatni pierwiastek U². Dla X_0=dy²/(y+a) wartość wielomianu wynosi
\[
X_0\left(\frac{2a²y}{y+a}-b²\right).
\]
Jeśli (2a²-b²)y>ab², to U²<X_0, a więc W>(1+a/y)U>=(1+u/y)U. Pochodna fazy jest ściśle ujemna. Sprawdzone stałe transportu zapewniają tę nierówność od początku przekątnej: w A=a/b i d_0=(x-a)/b wystarczy (2A²-1)(A+d_0)>A; jego lewa strona minus prawa rośnie w A>=.99 i d_0>0.

[dual_gauss_more_poles_certificate.py](dual_gauss_more_poles_certificate.py) potwierdza dla modelowej pary 1,2 i wszystkich rzeczywistych z>=3 ujemność fazy na 488 komórkach i łącznikach przy kappa_* z noty II. Górne granice: środkowy pion -0.2066203, zewnętrzny pion do przekątnej -0.00050314, łącznik -0.3926352, początek przekątnej -0.00090170 (bezpiecznie zaokrąglać w górę). W samym siodle Re(w_*²)>0.042411. Przy dowolnej ustalonej trzeciej intensywności z>2 tłumienie w siodle ma ścisły dodatkowy zapas. Pełne przeniesienie na wszystkie rzędy i czasy wymaga wspólnego transportu oraz kontroli jądra; nie wnioskujemy z samego lokalnego zapasu o nieskończonym szeregu residuów.

Dla skończonego splotu o różnych intensywnościach a_i współczynniki wykładnicze są proporcjonalne do 1/prod_{j!=i}(a_j-a_i). Dalsze bieguny zmieniają względną stałą amplitudy drugiego składnika, nie jego funkcję wykładniczą S_lambda. Stabilność pierwszej pary jest proponowaną konsekwencją osłon, nie uniwersalnym twierdzeniem dla wszystkich lambda.

## 3. Ograniczenie uogólnienia na wszystkie lambda

Przy tau=0, delta=1-1/lambda, równanie siodła (w+a)T=delta w² po podniesieniu do kwadratu daje
\[
P(w)=(1-\delta²)w^4+(2-\kappa)w²+2ab²w+\kappa²/4.
\]
Dodatni podwójny pierwiastek spełnia P=P'=0. Eliminacja:
\[
(1-\delta²)x³=ab²+\kappa²/(4x),\quad
\kappa-2=2(1-\delta²)x²+ab²/x.
\]
Pierwsze równanie dla ustalonego kappa ma dokładnie jedno dodatnie rozwiązanie (lewa strona minus prawa rośnie ściśle). Dla x>a pierwotne równanie siodła ma właściwy znak. [dual_gauss_collision_certificate.py](dual_gauss_collision_certificate.py) potwierdza zmianę znaku reszty drugiego równania oraz fazę w całym przedziale zawierającym zderzenie:

| lambda | przedział kappa zderzenia | osłona Re S przy zderzeniu |
|---:|---:|---:|
|305|[2.62968650,2.62968653]|(-0.00035,-0.00031)|
|306|[2.62884702,2.62884706]|(0.00071,0.00076)|
|500|[2.51653641,2.51653643]|(0.1508,0.1509)|

Są to lokalne certyfikaty kolizji i jej fazy. Nie dowodzą globalnej jednoznaczności krzywej przejścia w lambda ani pełnego nowego reżimu wyznacznika; wykazują, dlaczego założenie o zawsze rozdzielonej parze siodeł wymaga dodatkowego rozliczenia.

Asymptotyka dla lambda→infinity: eps=lambda^{-1/3}, kappa=2+c eps, w=x/eps. Wtedy eps P(w) dąży do Q=2x^4-cx²+2a_0 b_0²x, a_0=3^{-1/4}, b_0²=2a_0². Dodatni podwójny pierwiastek Q ma x=a_0, c=6a_0²=2sqrt(3); Q_c=-a_0² i Q_xx=12a_0² są niezerowe. Twierdzenie o funkcji uwikłanej dla (eps P,partial_x(eps P)) daje
\[
\kappa_{\rm coll}=2+2\sqrt3\,\lambda^{-1/3}+O(\lambda^{-2/3}).
\]
Z funkcji pierwotnej z noty II, v=(w-a+T)/b, q_0=b/(R+a), przy kolizji Re S dąży do 2log(1/q_{0,lim})=log(2+sqrt3)>0: człon -a²+b²/2 znika w granicy, (kappa-2)log v→0, w²/lambda→0 i iloraz (v-q_0)/(1+q_0 v)→1/q_0. Jest to asymptotyka kolizji, **nie** asymptotyka m(r)/r.

## 4. Próg rzeczywistej pierwszej pary Riemanna

[dual_riemann_actual_poles.py](dual_riemann_actual_poles.py) wykorzystuje przedziały FLINT dla gamma_1,gamma_2,gamma_3. Kontrakcja w dysku zespolonym i odrzucenie niewłaściwego znaku po podniesieniu do kwadratu izolują prawe górne siodło w pobliżu w=1.163365566+1.139186447i. Dla H(kappa)=Re S_lambda(w_*(kappa,0)) otrzymujemy
\[
H(3.05379749697)>1.8642\cdot10^{-12},\quad
H(3.05379749699)<-4.5172\cdot10^{-12}.
\]
Na wspólnej karcie pochodna H należy do (-.31908,-.31907), Re partial_tau S do (-.56099,-.56098). Stąd skalarne przejście
\[
3.05379749697<\kappa_R<3.05379749699.
\]
Re w_*²>0.05567, zatem siodło leży przed przekątną. Poziomica Re S=0 ma niezerową prędkość fazy: Theta' należy do (.32890025,.32890419) na karcie tau=0; współczynnik sprzężenia modelu globalnego rho należy do (.24977339,.24977346). Dla małego dodatniego tau potrzebujemy tylko rho>.24 i fazy o dodatniej prędkości około .329, co przechodzi przez ciągłość po wybraniu lokalnej karty. Weryfikacja spójności gałęzi logarytmów i tożsamości pochodnych należy do audytu fazy.

Certyfikat wspólnego konturu dla B=3.13 i rzeczywistych z>=B: 4 komórki centralne, 642 zewnętrzne do przekątnej, łącznik. Górne granice bezpiecznie zaokrąglone:
- centralny pion -0.11678;
- zewnętrzny pion -0.0005006;
- łącznik -0.43807;
- początek przekątnej -0.0012706.
Dodatnie marginesy separacji od cięcia, bypassu, jedynego maksimum pionowego dla drugiego składnika oraz stałe transportu są testowane w dalszej części skryptu. Rachunki dla starego szerokiego podziału B>=10^17 zachowano dla odtwarzalności; zastępuje je węższy klin z §5. Nie utożsamiamy testowania stałych transportu z niezależnym sprawdzeniem wszystkich jego analitycznych tożsamości.

## 5. Nieskończony ogon bez RH

B=313/100, eps=10^{-12}. W znormalizowanej skali wszystkie bieguny z poza pierwszymi dwoma są wewnątrz klina |Im z|<eps(Re z-B), Re z>B. Istotnie dla zera 1/2+Delta+i gamma mamy
\[
z=(\gamma²-\Delta²-2i\Delta\gamma)/\gamma_1².
\]
Do wysokości T0=3·10^12 wszystkie zera są proste na prostej, a trzeci biegun >B. Powyżej T0, |Delta|<=1/2 i
\[
\frac{|\Im z|}{\Re z-B}
\le \frac{\gamma}{\gamma²-1/4-B\gamma_1²}
\le\frac{T_0}{T_0²-1/4-B\gamma_1²}<10^{-12}.
\]
Ostatnia nierówność jest certyfikowana.

Niech Gamma_B biegnie od nieskończoności po dolnym promieniu z=B+s(1-i eps) do B, a następnie górnym z=B+s(1+i eps) ku nieskończoności. Dla t>=0:
\[
\widehat f(t)=c_1 e^{-t}+c_2 e^{-\lambda t}+
 \int_{\Gamma_B} e^{-zt}\,d\nu(z),\quad
d\nu(z)=\frac{\widehat L(-z)}{2\pi i}\,dz .
\]
Znak orientacji: po zmianie z=-s z oryginalnego pionu Bromwicha otrzymujemy pion w górę po lewej stronie biegunów. Przesunięcie go na Gamma_B daje wkłady -Res_{z=lambda_j} Lhat(-z)=c_j. Tylko pierwsze dwa bieguny są przekraczane. Na obszarze między tymi drogami daleko od początku promieni Re sqrt(-z) rośnie co najmniej jak stała razy sqrt(|z|); na brzegu klina stała zależy od eps>0. Stąd wzór Stirlinga dla xi i zeta→1 po prawej stronie dają |Lhat(-z)|<=exp(-c_eps sqrt(|z|) log|z|) od pewnego punktu. Łuki domykające można wziąć w tych sektorach z Re z ograniczoną z dołu przez pierwotny pion. To uzasadnia deformację i całkowalność wszystkich ustalonych potęg z w mierze; na skończonej części Gamma_B nie ma biegunów. W szczególności ||nu||<infinity. Nie potrzeba odległości pomiędzy poszczególnymi zerami wewnątrz klina. Brak RH może zmieniać miarę, ale nie powyższą lokalizację.

Po deformacji kwadratowej, przez Fubini na pierwotnym pionie i skończoną wariację, otrzymujemy dokładną perturbację momentową jako sumę drugiego składnika i całki po Gamma_B. Dla każdego ustalonego z prawa część Re z>0 pozwala deformować kontur w na skończone łuki i końcowe piony. Należy przechodzić do wspólnej całki po z dopiero przy odpowiedniej wspólnej majorancie; nie sumujemy residuów nieskończonej liczby biegunów.

## 6. Jawna globalna osłona skalarna

Dla Re w>a, D=w-a, v=(D+T)/b, q_0=b/(R+a), mamy |v|>1, Re v>0, 0<q_0<1. Funkcja pierwotna:
\[
\varphi=(D+2u)T+(2-\kappa)\log v+
\kappa\log((v-q_0)/(1+q_0v))-i\pi .
\]
Nierówności |(v-q_0)/(1+q_0v)|<=min(|v|,1/q_0) wynikają przez porównanie kwadratów modułów. Ponadto T-D=b/v i D(T-D)=b²(1-v^{-2})/2, u<=a, tau=a-u>=0. Po odjęciu w² część wielomianowa wynosi -a²-2tau D+D(T-D)+2u(T-D). Stąd
\[
E(w)=\Re(\varphi-w²)
\le -a²+b²+2ub+2\log(1/q_0)
-(\kappa-2)\log_+(q_0|v|).
\]
Dla Re z=U>0, Im z=V, w=x+iy zachodzi dokładna tożsamość
\[
\Re(w²/z)=x²/U-(Uy-Vx)²/[U(U²+V²)] .
\]
W szczególności przy U>=2, a>=20 i a<x<a+1/4, z b²<=2 i q_0^{-1}<2a+1,
\[
\Re S_z\le -a²/4-(\kappa-2)\log_+(|y|/(R+a)).
\]
Wystarczy sprawdzić -a²/4+2+3a+2log(2a+1)+a/4+1/32<0 od a=20, a następnie ujemność pochodnej tej osłony. Użyto |v|>=|y|/b na prawym pionie. Zysk pochłania wzrost długości konturu O(a+1); np. całka z (max(1,|y|/(R+a)))^{-p(kappa-2)} jest O(R+a) dla dużych p.

Dla a<=20 prowadzimy wspólny kontur do przekątnej, następnie po niej do Y+iY, Y=1000, i dalej pionem Re w=Y. Na odcinkach przed przekątną Re w²>=0, zaś dla z w klinie różnica względem rzeczywistego B w osłonie jest <=2 eps Y²/B. Na przekątnej tę samą granicę uzyskujemy bezpośrednio; na końcowym pionie y>=Y maksimum Re(w²/z) przy ustalonych x=Y,z jest osiągane dla y=Y lub wcześniej (|V|<=eps U), zatem granica pozostaje ważna. Rachunek na pionie: |v|>=2y/b-1>=y, q_0^{-1}<=41, |T-D|<=b/y. Dokładne D(T-D) pozwala zastąpić b² przez b²/2+b²/(2y²). Wykorzystujemy a>=.99, kappa>=3 i monotoniczność -a²+2log(2a+1). Otrzymujemy
\[
\Re S_z(Y+iy)
\le -.93-(\kappa-2)\log(y/Y)\quad(y\ge Y)
\]
z konserwatywnym zapasem po sprawdzeniu stałych. [dual_riemann_narrow_wedge.py](dual_riemann_narrow_wedge.py) potwierdza: nachylenie <3.334e-13; dodatkowy koszt <6.4e-7; rezerwa po dodaniu a²/4 dla a=20 większa niż 25.54; górna granica na końcowym pionie <-.9338. Przy transporcie właściwych skończonych odcinków z certyfikatu §4 (jak w nocie II), ich zapas po perturbacji klinem jest < -4e-4. Dla kappa bliskiego kappa_R od dołu i tau bliskiego zera wystarcza ciągłość ścisłych nierówności na lokalnej karcie. Zapisane liczby nie zastępują audytu ruchomego konturu dla wszystkich parametrów.

Ważne: drugi składnik, o rzeczywistym z=lambda<B, ma własny kontur siodłowy z noty II dla obszaru a<=20. Nie przypisujemy mu zapasu -4e-4 przy jego krytycznym przejściu. Dla a>=20 można użyć wspólnej dalekiej osłony Re z>=2.

## 7. Przejście macierzowe — projekt obydwu granic

Kompaktacja fazy referencyjnej: zeta=(w-a)/b, q=b/a, eta=u/a,
\[
b²=\frac{2}{1+2\eta/(\sqrt{1+q²}+1)},\quad
\partial_\zeta\varphi=2b²(1+\eta/(1+q\zeta))\sqrt{1+\zeta²}.
\]
Używany prostokąt 0<=q<=100/99, 0<=eta<=1, 1<=b²<=2 obejmuje granice parametrów fizycznych. Biegun -1/q nie wchodzi do pasa Re zeta>=-1/4. Cięcie i soczewki mają stałe końce ±i. Wewnątrz cięcia gradient nie znika, poza dyskami końców używamy regularnej poziomicy; na ogonach pionowych Re phi<=-2 int_1^y sqrt(s²-1)ds. Przy końcu i faza ma współczynnik (4/3)b²(1+eta/(1+iq))sqrt(2i) przy (zeta-i)^{3/2}, oddzielony od zera. Nota II zawiera skok U i jego faktoryzację. W lokalnej zmiennej chi=(-3phi/4)^{2/3} projektujemy parametryks Airy'ego.

Dodatkowy rachunek lokalny: omega=e^{2pi i/3}, A_j=(omega^j Ai(omega^j xi), omega^{2j} Ai'(omega^j xi))^T, A_0+A_1+A_2=0. Proponowane cztery macierze sektorowe (w kolejności od sektora nad dodatnią osią) to [A_0,-A_2], [-A_1,-A_2], [-A_2,A_1], [A_0,A_1]. Na wspólnych promieniach skoki otrzymuje się z równania połączeniowego. Konieczne jest zachowanie orientacji, odpowiedniej gałęzi chi, e^{-p phi sigma_3/2} lub równoważnego gauge oraz dokładnego prefaktora E:
\[
P=E{\cal A}(p^{2/3}\chi)e^{-p\varphi\sigma_3/2},\quad PN^{-1}=I+O(p^{-1}).
\]
Nie wystarczy sama tabela sektorów. Do niezależnego audytu pozostaje literalne dopasowanie do orientacji noty II przy obu końcach, jednolite ograniczenie norm Cauchy'ego na rodzinie soczewek i dysków oraz kontrola osłony na konturach perturbacji, zwłaszcza w kompaktacji q eta=0. Dla norm Cauchy'ego proponujemy lokalną parametryzację gładkich łuków (transformata Hilberta) i poprzecznych połączeń (jądro 1/(s+t)), ze wspólnymi kątami i stałymi. Pełna konstrukcja A-RHP z noty II nadal wymaga weryfikacji.

**Dokładne potrzebne wejście:** na konturach perturbacji, w zmiennej zeta i przy spójnej normalizacji affine, U=N+O(1/p) oraz U'=N'+O(1/p) z odpowiednią jednostajnością i osłoną ogonów. Z Christoffela–Darboux, po ustaleniu znaku,
\[
\widetilde K_p(w,z)=\frac{\det[U_1(w),U_1(z)]}{z-w}.
\]
Na przekątnej stosujemy pochodną, dla oddalonych argumentów bezpośrednią osłonę; czynnik 1/b kasuje się z Jacobianem w zmiennej zeta. Wystarcza wspólna osłona jądra wraz z całkowalnością względem rzeczywistych konturów perturbacji. Różne kontury drugiego składnika i ogona można traktować jako rozłączną sumę dróg w skończonym rozwinięciu Fredholma; jądro jest oceniane również między różnymi drogami. Dzięki ||nu||<infinity i |z^{-1/2}|<=B^{-1/2} stała z miary spektralnej nie zależy od p. Wykładniczy zapas oraz osłona logarytmicznych ogonów z §6 pozwalają kontrolować całkowitą wariację efektywnej miary, w tym wspólny czynnik O(a+1) dla a>=20. Pod założeniem powyższego wejścia Hadamard daje sumowalną majorantę h^{h/2} M^h/h!, M=O(exp(-cp)), dla wszystkich h<=p. To jest właściwa kontrola także mieszanych minorów z nieskończonym ogonem.

Dla p ograniczonego, m→infinity stosujemy elementarny argument z §7 noty II: nieskalowany pion w_raw=c+iy, c=t+sqrt(t²+2m), po zmianie bazy momentów do wielomianów w y znormalizowana referencja zbiega jednostajnie (w t) do dodatnich wag Gaussa o parametrze z [1/4,1/2]. Dla intensywności z z ogona oraz z=lambda, dzięki tożsamości z §6,
\[
\left|e^{-c²/4+(c+iy)^2/(4z)}\right|
\le e^{-(1-1/\Re z)c²/4}.
\]
Aby uzyskać wspólną całkowalną majorantę w y dla małego p, korzystamy dodatkowo z wąskiego klina i podziału względem |y|/c lub z czynnika (1+y²/c²)^{-m/2} z wagi. Dla ustalonego p całki wielomianowych momentów rosną najwyżej wielomianowo w c, czego sam zapis powyższego oszacowania jeszcze nie gwarantuje jednostajnie dla nieograniczonego c; potrzebny jest rachunek tłumienia w c. Na przykład dla m>2p, po y=c v otrzymujemy O_p(c^{2p-1}) exp(-c²/8) z całki (1+v²)^{-m/2}, jednolicie w m od ustalonego minimum. Ponieważ c²>=2m, to daje wykładniczo małą poprawkę, jednostajnie w t. Dodatniość referencji i odwracalna zmiana bazy zapewniają znak. Łącząc duże p i ograniczone p przy m=ceil(kappa_0 r), dla każdego kappa_0>kappa_R dostatecznie blisko progu, uzyskujemy warunkowo
\[
\limsup_{r\to\infty} m_{f(\cdot²)}(r)/r\le\kappa_R .
\]

Dolna granica: dla kappa<kappa_R blisko przejścia istnieje dodatni czas tau_c z Re S_lambda(w_*)=0 i Re partial_tau S<0. Dobieramy czas o O(log p/p) od tau_c, aby moduł wiodącego wkładu Z_p z górnego siodła dążył do 1. Ujemny znak c_2 włączamy w konwencję 1-pierwszy wkład, stałe |c_2/c_1| i lambda^{-1/2} w amplitudę. Z A-RHP i jednostajnej asymptotyki Gaussa w obu oknach, z osłoną przekątnej, otrzymujemy jak w nocie II:
\[
1-2\Re Z_p+(1-\rho)|Z_p|²+o(1).
\]
Ogon spektralny nie zmienia tej asymptotyki, jeśli spełnione są wspólne osłony z §6: jego efektywna masa jest wykładniczo mała. Minory o co najmniej trzech węzłach z dwóch okien zanikają dla ustalonego h przez współliniowość wierszy w granicy, a przejście do całej sumy zapewnia Hadamard i O(1) masa okien. Z gładkiej wiodącej amplitudy, nie z różniczkowania nieznanego o(1), faza kolejnych całkowitych m zmienia się o Theta'(kappa)+o(1). W lokalnej karcie wokół przejścia 27 sąsiednich wartości wystarcza na pokrycie pełnego okręgu z krokiem <.36. Wybieramy |arg Z_p|<=.36+o(1), rho>.24 i dostajemy 2-.24-2cos(.36)<-.11. Dziedziczenie przez całkowanie daje warunkowo liminf>=kappa_R.

**Docelowa teza:** lim m_{f(·²)}(r)/r=kappa_R. Oba kierunki nie wymagają RH jako hipotezy spektralnej, ale wymagają A-RHP, audytu lokalnej fazy, transportu i jednostajnej asymptotyki siodłowej. Nie oznaczamy ich jako formalnie ukończonych.

## 8. Powrót do alpha=1: algebraiczne kryterium dla D(n,r)

W normalizacji F(s)=sum_{j>=0}(beta_j/beta_0)s^j, niech h_k=[z^k]1/F(-z), h_k=0 dla k<0. Odpowiada to momentom int t^k f(t)dt/k!. Dualna tożsamość (komplementarne minory trójkątnej macierzy Toeplitza, równoważnie dualna Jacobi–Trudi dla prostokąta) daje
\[
D(n,r)/\beta_0^r=\det[h_{r+j-i}]_{0\le i,j<n}.
\]
Po odwróceniu kolejności wierszy jest to podpisany Hankel:
\[
(-1)^{n(n-1)/2}\det[h_{r-n+1+i+j}]_{0\le i,j<n}.
\]
Przy skalowaniu f do fhat mamy hhat_k=a_1^k h_k; wspólny mnożnik wyznacznika jest dodatni (a_1^{nr}). Używamy tej samej skali biegunów i momentów.

Załóżmy r>=n-1, n>=1. Wydzielmy pierwsze n prostych rzeczywistych biegunów a_i w wybranej skali, 0<a_1<...<a_n<B, z c_i o znaku (-1)^{i-1}. Zakładamy legalną reprezentację ogona miarą o skończonej wariacji na |z|>=B i Re z>0, bez innych pominiętych biegunów przed nią. Przy k>=0 mamy dokładnie
\[
h_k=\sum_{\ell=1}^n c_\ell a_\ell^{-(k+1)}
 +\int z^{-(k+1)}d\nu(z).
\]
Ta formuła wynika z całkowania exp(-zt) przeciw t^k/k! (wymagamy wspólnej całkowalności, np. Re z>=B). Dla r>=n-1 wszystkie używane momenty są nieujemnych indeksów.

Wprowadźmy wielomiany Lagrange'a P_i stopnia n-1 w węzłach x_i=1/a_i, P_i(x_j)=delta_ij. Po rzeczywistej odwracalnej kongruencji macierz Hankela rozkłada się dokładnie na
\[
D_0+E,\quad (D_0)_{ii}=c_i a_i^{-L},\quad
E_{ij}=\int P_i(1/z)P_j(1/z)z^{-L}d\nu(z),\qquad L=r-n+2.
\]
E jest rzeczywista symetryczna dzięki sprzężeniu miary. D_0 ma podpis naprzemienny i sign det D_0=(-1)^{n(n-1)/2}. Niech M_i=max_{|x|<=1/B}|P_i(x)|. Po dodatniej kongruencji |D_0|^{-1/2}, diagonalna referencja J ma wartości ±1, a moduły wpisów błędu są <=||nu|| B^{-L} u_i u_j, u_i=M_i a_i^{L/2}/sqrt(|c_i|). Z Cauchy'ego–Schwarza:
\[
\||D_0|^{-1/2}E|D_0|^{-1/2}\|_2
\le ||\nu||\sum_{i=1}^n \frac{M_i^2}{|c_i|}
\left(\frac{a_i}{B}\right)^L .
\]
Jeżeli prawa strona <1, to J+s E_norm jest nieosobliwa dla s w [0,1] (odwracalność z normy względem J), a jej rzeczywista determinanta zachowuje znak. W konsekwencji
\[
\boxed{||\nu||\sum_{i=1}^n \frac{M_i²}{|c_i|}
 (a_i/B)^{r-n+2}<1\ \Longrightarrow\ D(n,r)>0.}
\]
Jawna osłona M_i <= prod_{j!=i}(1/B+1/a_j)/prod_{j!=i}|1/a_i-1/a_j| jest wystarczająca. Jest to ścisłe kryterium przy wymienionych przesłankach. Zaletą jest brak indywidualnego oszacowania dalszych residuów, także nierzeczywistych. Dla ustalonego n i B>a_n daje dodatniość wszystkich wystarczająco dużych r, o ile pierwsze n biegunów są znane jako rzeczywiste, proste i właściwie uporządkowane. **Nie jest jeszcze nowym nieograniczonym obszarem**: stałe zależą od n, od separacji węzłów i od wariacji miary. Nie wykazano ich wymaganej jednostajności ani dodatniości bloku z nieznanymi nierzeczywistymi biegunami.

Następne zadanie: zastąpić indywidualne P_i przez kongruencję całych bloków spektralnych, ustalić właściwy podpis bloku i porównać jego najmniejsze wartości singularne z całkowitą wariacją ogona. Samo grupowanie nie gwarantuje podpisu; nierzeczywiste bieguny muszą pozostać przedmiotem dowodu, nie założenia.

## 9. Reprodukcja i audyt

W bieżącej sesji ponownie uruchomiono cztery oryginalne skrypty z włączonymi asercjami (Python, mpmath interval arithmetic). Wszystkie zakończyły się PASS:
- [dual_gauss_more_poles_certificate.py](dual_gauss_more_poles_certificate.py), SHA256 a2925842fe6f2c2bcbbc01649ebb234ee78a8f996238801280cc2f399dc75d24
- [dual_gauss_collision_certificate.py](dual_gauss_collision_certificate.py), SHA256 2b48a129c61223a9700e9eb9d3bf1218a7ae692f1dbe32a1ad6efb1511951ae8
- [dual_riemann_actual_poles.py](dual_riemann_actual_poles.py), SHA256 0e62a4c9ad64e87be665afb91344ca7e5d65d3653d0081a201575c4fbafa8d81
- [dual_riemann_narrow_wedge.py](dual_riemann_narrow_wedge.py), SHA256 291686e9750dd528f104fad21a9fe4928989ec7031dc7bd6c71478b7456e7879

Do niezależnego audytu: (i) wszystkie tożsamości transportowe i wybór gałęzi, zwłaszcza ruchome końce konturu; (ii) orientacje i prefaktory obu parametryksów Airy'ego oraz wspólna norma Cauchy'ego; (iii) osłona jądra także pomiędzy różnymi drogami perturbacji i przy nieskończonych ogonach; (iv) względna asymptotyka lokalnego wkładu z jego podpisem, sprzężeniem i fazą; (v) przejścia Fubini/deformacji całki po klinie oraz dokładne normalizacje momentów. Testy przedziałowe dotyczą skalarnej fazy i stałych, nie całego RHP ani niezależnej weryfikacji implementacji mpmath.

Nie zmieniamy Lean, CI, wcześniejszych not ani planu publikacji.
