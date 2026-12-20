# Dualna regularizacja: dwa rzeczywiste bieguny i próg 3,1

Projekt Zrozumienie · 20 XII 2026 · nota do niezależnego audytu.

**Status.** Rozliczamy skalarną geometrię fazy i certyfikat konturu dla modelu dwóch biegunów 1,2. Przejście od tej fazy do pełnej asymptotyki macierzy momentów pozostaje projektem dowodu. Nie ogłaszamy bezwarunkowego twierdzenia o limsup, dokładnej granicy ani wyniku o pełnym jądrze dualnym Riemanna. Żadna część noty nie zakłada RH.

## 1. Wynik, który chcemy uzyskać

Niech
\[
g(t)=e^{-t^2}-e^{-2t^2},\quad t\ge0,\qquad
If(t)=\int_t^\infty f(s)\,ds,
\]
\[
T_{p,m}(g;t)=(-1)^{p(p-1)/2}
\det[(I^m g)^{(i+j)}(t)]_{0\le i,j<p}.
\]
Przez m_g(r) oznaczamy najmniejszy całkowity poziom całkowania dający RR do rzędu r na sumach rosnących nieujemnych węzłów, w słabej konwencji. Mnożnik dodatni nie zmienia minimum. Model jest deformacją kwadratową gęstości splotu dwóch rozkładów wykładniczych o intensywnościach 1,2.

**Certyfikowany wynik skalarny:** dla kappa >= 31/10, tau >= 0 istnieje opisany niżej kontur Gamma(kappa,tau), położony po prawej stronie proponowanego cięcia, na którym Re S <= -0.007, z dodatkowym kwadratowym zanikiem na ogonach.

**Docelowy wniosek warunkowy:** po domknięciu wejść M1–M3 z §7
\[
\limsup_{r\to\infty} m_g(r)/r\le31/10.
\]
Wcześniejszy model siodłowy sugeruje próg około 3.06153. Nie jest to jeszcze certyfikowana dokładna granica. Nie znamy asymptotycznego oszacowania dolnego odpowiadającego tej wartości.

Dodatkowy skończony wynik, niezależny od modelu konturowego: T_{97,264}(g;9/8)<0, a więc m_g(97)>=265. Ponownie wykonany certyfikat tego świadka jest w [witness.py](witness.py). Świadek nie daje sam z siebie dolnej granicy liminf.

## 2. Dokładna reprezentacja momentowa

Dla a>0 transformata bilateralna Gaussa wynosi sqrt(pi/a) exp(z^2/(4a)). Na pionie Re z=c>0, dla całkowitego m>=0:
\[
I^m e^{-at^2}=\frac{\sqrt{\pi/a}}{2\pi i}
  \int_{\Re z=c} z^{-m} e^{z^2/(4a)-tz}\,dz.
\]
Jest to dokładne przez odwrócenie transformaty i całkowanie e^{-zs}; różniczkowanie mnoży wagę przez (-z)^j. Zanik gaussowski na pionie uzasadnia zamiany.

Skalujemy z=2 sqrt(p) w, kappa=m/p, tau=t/sqrt(p), i usuwamy dodatnie stałe oraz znaki wierszy i kolumn. Referencyjna macierz momentowa ma wagę e^{-p V(w)}; pełna waga to
\[
e^{-pV(w)}(1-2^{-1/2}e^{-pw^2/2}),\qquad
V(w)=\kappa\log w-w^2+2\tau w .
\]
Potęga w^{-m} jest jednoznaczna dla całkowitego m. Gauss referencyjny ma ścisłe wymagane znaki na każdym poziomie: e^{-(x+y)^2}=e^{-x^2}e^{-y^2}e^{-2xy}, a wykładnicze jądro e^{-2xy} jest ściśle regularne znakowo dla różnych uporządkowanych węzłów. Całkowanie zachowuje znak przez Andréiefa / odejmowanie kolumn. W szczególności macierze momentowe odniesienia są nieosobliwe (ścisłość wrońskianów można także otrzymać z argumentu Grama).

## 3. Faza referencyjna i końce cięcia

Niech A=a+ib, b>0, u=a-tau>0, R=sqrt(a^2+b^2). Ustalamy gałąź
\[
T(w)=\sqrt{(w-a)^2+b^2},\qquad T(w)\sim w-a\quad(w\to\infty).
\]
Prawa gałąź ma Re T>0 przy Re w>a. Proponowane cięcie znajduje się między A i bar A. Warunki normalizacji g-funkcji G(w)=log w+O(1/w) i usunięcia bieguna w zerze dają
\[
\varphi'(w)=2(1+u/w)T(w),\quad
2uR=\kappa,\quad b^2=2-\kappa+2au.
\]
Istotnie G'=(V'+varphi')/2 ma współczynnik 1/w wtedy i tylko wtedy, gdy kappa+b²-2au=2; w zerze lewa gałąź T(0)=-R kasuje residuum kappa/2-uR. Przyjmujemy varphi(A)=0 na prawej stronie i
\[
S(w)=\varphi(w)-w^2/2 .
\]
Dla tau=0,
\[
a^2=(\kappa-2+2\sqrt{\kappa^2-\kappa+1})/6,
\quad b^2=2-\kappa+2a^2.
\]
Dla kappa>=3.1 mamy a/b>1 oraz b>1. W miarę wzrostu kappa, a rośnie, b maleje do 1, więc a/b rośnie. Dla tau>=0 równania zachowują rozwiązanie: niech a=tau+u, b²=2-kappa+2u(tau+u); z 2uR=kappa wynika jednoznaczne dodatnie rozwiązanie (na dopuszczalnym obszarze b²>0 lewa strona rośnie z u; kontynuację zapewnia poniższy układ i b'>=0). W §5 podajemy pochodne.

Siodła zaburzenia spełniają (w+u)T(w)=w²/2. Przy tau=0 kwadrat tej równości prowadzi do
\[
(3/4)w^4+(2-\kappa)w^2+2ab^2w+\kappa^2/4=0 .
\]
Kwadrat może wprowadzić niewłaściwą gałąź; do testu znaku zawsze używamy pierwotnej fazy, nie tylko pierwiastka wielomianu.

## 4. Certyfikat na karcie bazowej

kappa=31/10, tau=0. Używamy
\[
c=23/20,\quad X=6/5,\quad y_0=3/5.
\]
Kontur na górnej półpłaszczyźnie składa się z pionu X+iy dla 0<=y<=y0, poziomego łącznika do c+iy0 i pionu c+iy dla y>=y0. Dolna połowa jest sprzężona. Pion przez siodło nie był legalnym wyborem, bo przecinał łuk cięcia; ta droga omija łuk.

Dla prawej gałęzi:
\[
\Re\varphi(a)=-2a\left[R\,\operatorname{atanh}(b/R)-b\right].
\]
Dla x>a, y>=0, piszemy T(x+iy)=U_0+iV_0, gdzie
\[
U_0=\sqrt{(D_0+\sqrt{D_0^2+4(x-a)^2 y^2})/2},\quad
D_0=(x-a)^2+b^2-y^2,\quad V_0=(x-a)y/U_0.
\]
Wtedy
\[
\partial_y\Re\varphi(x+iy)=
2\{a y U_0/(x^2+y^2)-(1+a x/(x^2+y^2))V_0\}.
\]
Wzdłuż osi rzeczywistej integrujemy 2(1+a/x)T(x). Na łączniku korzystamy z dodatniości pochodnej Re varphi względem x, tak że górną granicą Re S jest Re varphi(X+iy0)-(c²-y0²)/2.

[phase_certificate.py](phase_certificate.py) liczy przedziałowe sumy Riemanna dla tych pochodnych i ogranicza **wszystkie punkty w każdej komórce**, nie tylko próbki. Uruchomiono ponownie Python / mpmath 1.3.0, iv.dps=45; wszystkie asercje przeszły. Górne ograniczenia zaokrąglone w kierunku bezpiecznym:

| Fragment | Górna granica Re S |
|---|---:|
| środkowy pion | -0.33264 |
| poziomy łącznik | -0.27389 |
| zewnętrzny pion, y0<=y<=2 | -0.01074 |
| wartość przy y=2 | -1.13446 |

Dodatkowo skrypt sprawdza na pionie c, y>=2, warunki U_0<=4(c-a)/3 oraz U_0²<=c(c-a), skąd (Re S)'<=-y/2. Stąd zanik co najmniej -(y²-4)/4 względem wartości przy y=2. Wniosek bazowy: Re S<-0.008 na całym konturze.

Uwaga o certyfikacji: użyto przedziałowej biblioteki mpmath (nie Lean ani niezależnego dowodu implementacji arytmetyki). Skrypt weryfikuje nierówności skalarne i stałe transportu. Nie certyfikuje rozwiązania problemu Riemanna–Hilberta ani błędu macierzowego.

## 5. Transport do wszystkich kappa>=3.1, tau>=0

Zamrażamy w znormalizowanej zmiennej zeta=(w-a)/b kształt konturu z §4. Oznaczamy
\[
d_C=(c-a_0)/b_0,\quad d_X=(X-a_0)/b_0,\quad Y_0=y_0/b_0,
\]
gdzie a_0,b_0 to wartości bazowe. Pionowe części mają d=d_C lub d_X, na łączniku d pomiędzy nimi; 0.098<d<0.147. Niech
\[
A_0^*=a/b,\quad U=u/b,\quad W=A_0^*+\zeta,\quad Z=\sqrt{1+\zeta^2}.
\]
W tym rozdziale piszemy A_* zamiast A_0^*, żeby odróżnić od zespolonego końca cięcia. Mamy A_*>1, 0<U<=A_*. Normalizowana faza:
\[
S/b^2=2\int_i^\zeta(1+U/(A_*+\xi))\sqrt{1+\xi^2}\,d\xi-(A_*+\zeta)^2/2 .
\]
Całkę prowadzimy na prawej gałęzi od i (graniczna wartość), np. najpierw wzdłuż osi urojonej od i do iy, a następnie poziomo do d+iy.

### 5.1. Rozdzielenie od prawego łuku poziomicy

Dla 0<=y<1, H=sqrt(1-y²), r_*=sqrt(A_*²+1), mamy
\[
\Re\varphi(a+iby)/b^2=-2U[r_*\operatorname{atanh}(H/r_*)-H].
\]
Na prawo od tej prostej dla 0<=y<=1 zachodzi Re Z>=H i
\[
\partial_d \Re(\varphi/b^2)\ge
2H(1+U(A_*+d)/((A_*+d)^2+y^2)).
\]
Na odcinku 0<=d'<=d funkcja x/(x²+y²) jest nierosnąca dla x>=A_*>=1>=y. Zatem wystarczy
\[
d\left(1/U+(A_*+d)/((A_*+d)^2+Y_{\max}^2)\right)
>
r_*\operatorname{atanh}(H_{\max}/r_*)/H_{\max}-1,
\quad H_{\max}=\sqrt{1-Y_{\min}^2}.
\]
Dla środkowego pionu przyjmujemy (Ymin,Ymax)=(0,Y0), dla zewnętrznego (Y0,1). Skrypt sprawdza marginesy odpowiednio >0.0017 i >0.0055. Łącznik jest po prawej dzięki monotoniczności względem d. Przy y=1 Re varphi jest dodatnia dla d>0 przez bezpośrednią całkę poziomą.

Dlaczego nierówność się nie pogarsza? Po pomnożeniu przez A_*²+1 prawa strona jest nierosnąca w A_* (rozwinięcie atanh w dodatni szereg). Lewa rośnie przy spadku U i wzroście A_*. Także wzdłuż U=A_* oba składniki są niemalejące: (A_*²+1)/A_*=A_*+1/A_* oraz (A_*²+1)(A_*+d)/((A_*+d)^2+Ymax²), którego pochodna ma dodatni licznik, bo 2A_*(A_*+d)-A_*²-1>=0. Uzyskujemy prawy łuk Re varphi=0 dla 0<=y<1: Re varphi jest ujemna na d=0, rośnie ściśle w d>0 i jest dodatnia przed konturem. To lokalizuje proponowane cięcie. **Nie zastępuje to pełnej analizy znaków wszystkich skoków referencyjnego RHP.**

### 5.2. Zwiększanie kappa przy tau=0

Wówczas U=A_*. Z różniczkowania pod całką:
\[
\partial_{A_*}(S/b^2)=
2\int_i^\zeta \frac{\xi\sqrt{1+\xi^2}}{(A_*+\xi)^2}\,d\xi-(A_*+\zeta).
\]
Dla 0<=y<=1 moduł odcinka pionowego jest <=2/3, a poziomego <=2d(1+d²). Dla 1<=y<=1.6 część rzeczywista odcinka pionowego jest niedodatnia (na prawej gałęzi Z(iy)=i sqrt(y²-1)); poziomy koszt ma granicę 2d sqrt(d²+y²) sqrt(1+d²+y²). Certyfikat daje odpowiednio <0.96702 i <0.89399, wobec zysku A_*+d>1.098. Stąd Re S/b² nie rośnie. b²>=1, a b_0²<8/7, więc bazowy zapas -0.008 daje Re S<-0.007 do wysokości 1.6.

### 5.3. Zwiększanie tau przy ustalonym kappa

Niech D=R²+2au+u². Z równań końców:
\[
a'=(R²+au)/D,\quad b'=ub/D,\quad u'=-(au+u²)/D.
\]
W szczególności A_*'=R²/(bD)>0 i U'=-u(a+2u)/(bD)<0. Rozwiązanie pozostaje regularne, b>=1. Istnieje dla wszystkich skończonych tau: z 2uR=kappa mamy u<=kappa/(2a) dla a>0 i z b²=2-kappa+2au mamy b²<=2; równania i a'>0 nie dopuszczają ucieczki na skończonym odcinku.

Różniczkując varphi' w stałym w i używając varphi(A)=0 otrzymujemy partial_tau varphi=-2T(w). Na ruchomym konturze w=a+b zeta, w'=(R²+uw)/D. Stąd dokładnie
\[
\frac{dS}{d\tau}=\frac2D\left[\frac{uT(w)^3}{w}
-\frac12w(R²+uw)\right].
\]
Znak części rzeczywistej jest znakiem
\[
\Re\{UZ^3/W-W(A_*²+1+UW)/2\}.
\]
Dla y<=1.1 mamy |Z|<=sqrt(1+d²), U/|W|<=1; pierwszy koszt jest <=(1+0.147²)^{3/2}<1.03259. Zysk drugiego jest >=1.09558: gdy x²-y²<0, x=A_*+d, używamy U<=A_*<y<=1.1, w przeciwnym przypadku odrzucamy dodatni składnik. Dla 1.1<=y<=1.6 arg Z należy do [pi/3,pi/2], więc Re Z³/W<=0. Zysk jest dodatni dzięki 2+(1.098)²-1.6²>0 i U<=A_*. Wszystkie potrzebne stałe są sprawdzane w kodzie. Re S nie rośnie na tej części.

### 5.4. Jednostajny nieskończony ogon

Dla y>=1.6, d=d_C, piszemy Z=v+i d y/v. Kwadrat v jest dodatnim pierwiastkiem x²-(1+d²-y²)x-d²y²=0. Podstawienie x=16d²/9 daje wartość nieujemną dla y²>=16/7, więc v<=4d/3. Tym samym Im Z>=3y/4. Z pochodnej fazy wzdłuż pionu:
\[
\partial_y\Re(S/b²)
=2[Uy v/|W|²-(1+U\Re W/|W|²)\Im Z]+y.
\]
Ponieważ U<=A_* i |W|²>=(A_*+d)^2>=A_*, prawa strona <=(8d/3-1/2)y<-0.1y. Daje to ujemny kwadratowy ogon od wysokości 1.6. Łącznie z §§5.2–5.3: dla każdego kappa>=3.1 i tau>=0 otrzymujemy wskazany kontur z Re S<-0.007. W szczególności tłumienie w skalarnej wadze perturbacji jest wykładnicze w p.

## 6. Dokładna redukcja Fredholma

Niech A_p będzie referencyjną macierzą momentów, v(w)=(1,w,...,w^{p-1})^T, K^0(w,z)=v(w)^T A_p^{-1} v(z). Przy deformacji zachowującej momenty i odpowiednio wybranej gałęzi mamy dokładnie
\[
\frac{T_{p,m}(g;t)}{T_{p,m}(e^{-t²};t)}
=\det(I-A_p^{-1}\Delta A_p),
\qquad
\Delta A_p=2^{-1/2}\int v(w)v(w)^T e^{-pV(w)-pw²/2}\frac{dw}{2\pi i}.
\]
Skończone rozwinięcie Fredholma ma wyraz rzędu h równy
\[
\frac{(-1)^h}{h!}\int_{\Gamma^h}\det[K^0(w_i,w_j)]\prod_i 2^{-1/2}e^{-pV(w_i)-pw_i²/2}\frac{dw_i}{2\pi i}.
\]
Jeśli G, ell są znormalizowanymi funkcjami RHP, phi=2G-V-ell i
\[
\widetilde K(w,z)=e^{p\ell-pG(w)-pG(z)}K^0(w,z),
\]
to te same całki zawierają znormalizowane jądro i wagę 2^{-1/2}e^{p S(w)}dw/(2pi i). Ta tożsamość jest algebraiczna, nie jest oszacowaniem jądra.

## 7. Otwarte wejścia do twierdzenia o limsup

**M1: model referencyjny.** Na każdym zwartym zakresie kappa>=3.1, tau>=0 skonstruować legalną deformację problemu Riemanna–Hilberta: normalizacja G przy nieskończoności i 0, skok na prawym łuku, znaki wszystkich soczewek/łączników i pionów poza łukiem, brak niekontrolowanych konkurencyjnych cięć. Potrzeba jednostajnej separacji konturu perturbacji od soczewek oraz osłon modelu Airy'ego przy końcach. Nie wystarczy samo znalezienie pierwiastka siodłowego lub dodatnia odległość od prawego łuku.

**M2: jądro na konturze.** W tych samych zakresach udowodnić jednostajne ograniczenie znormalizowanego K na konturze, włączając przekątną (Christoffel–Darboux i pochodne) i nieograniczone ogony. Wystarczy np. |Ktilde(w,z)|<=C(1+|w|)^d(1+|z|)^d z ustalonymi C,d albo odpowiednia osłona macierzowa rzędu e^{o(p)}. Jeśli zachodzi taka osłona, §5 i Hadamard dają |c_h|<=h^{h/2} (C e^{-0.007p})^h/h! na zwartym zakresie parametrów (przy osłonie e^{o(p)} można zmniejszyć stałą wykładnika). Stąd iloraz =1+O(e^{-c p})>0. Nie ma niezależnego audytu M1–M2.

**M3: brzegi nieograniczonego zbioru parametrów.** Domknąć osobno duże tau, duże kappa, ich wspólny zakres oraz p ograniczone przy m rosnącym. Potrzebne ścisłe znaki wszystkich p<=r na poziomie m=ceil(3.1r). Wcześniejsze elementarne oszacowania Grama i gaussowskich pochodnych są wskazówką, nie włączamy ich bez osobnego rachunku do dowodu jednostajnego. Sama jednolita skalarna luka fazy nie gwarantuje jednolitej kontroli macierzy.

Po M1–M3 dodatniość podpisanych wrońskianów do rzędu r na całej półosi i kryterium Czebyszewa/Karlina dają m_g(r)<=ceil(3.1r) od pewnego rzędu. To kończy **implikację warunkową** z §1. Nie wyznaczamy jawnego początku.

Następny niezależny cel po górnej granicy: przy kappa poniżej przypuszczalnego progu opisać dwa sprzężone siodła, wykazać ujemny podpisany wyznacznik i kontrolę wszystkich pozostałych wkładów; dodatni wykładnik amplitudy sam nie wystarcza.

## 8. Odtwarzanie i stan repozytorium

- python phase_certificate.py (mpmath==1.3.0; nie używać python -O). Oryginalny plik przekazany w rozmowie: SHA256 1cdd65718be3e50fd4b4ff28d28171dae550be0b115882ed6c1f98c68ae3a658.
- python witness.py (tylko biblioteka standardowa; 3072-bitowe wymierne przedziały dyadyczne). Sprawdza ujemny świadek dla p=97, m=264, t=9/8.
- Wykorzystana strategia macierzowa: [Deficyt II](../deficit-asymptotics/Tempo.tex), [Deficyt I](../deficit-asymptotics/Dowod_deficytu.tex). Ich dowody dotyczą innej wagi i nie wolno mechanicznie przenosić osłon.

Nie zmieniamy istniejących twierdzeń, Lean, CI ani planu publikacji. Nota dotyczy wyłącznie modelu dwóch biegunów, a nie RH ani pełnej odwrotnej transformaty Riemanna.
