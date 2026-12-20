# Dualna regularizacja Gaussa II — krytyczna stała dla biegunów 1,2

20 XII 2026 · Zrozumienie · kontynuacja [noty I](README.md), PR #245.

**Status:** projekt dowodu obu granic asymptotycznych, do niezależnego audytu. Certyfikaty skalarne odtworzono w bieżącej sesji. Nie utożsamiamy certyfikacji skalarnej z certyfikacją rozwiązania RHP ani z formalizacją Lean. Wynik dotyczy modelu dwóch biegunów po podstawieniu kwadratowym, nie pełnego jądra dualnego Riemanna. W szczególności nie jest dowodem RH.

## 1. Teza i granica weryfikacji

Dla g(t)=exp(-t²)-exp(-2t²), I f(t)=int_t^∞ f(s) ds, niech m_g(r) będzie minimum w słabej konwencji RR z noty I. Proponowane twierdzenie:
\[
\lim_{r\to\infty} m_g(r)/r=\kappa_*,
\qquad
3.0615287589<\kappa_*<3.0615287590.
\]
Liczbę kappa_* definiujemy jako jedyne zero H(kappa)=Re S(w_*(kappa,0)) na karcie [3.0615,3.0616], gdzie w_* jest wskazanym prawym górnym siodłem, a S jest fazą z §3 noty I.

**Rozliczone skalarne wejścia:** lokalizacja zera H, ścisłe przejście znaku, separacja zewnętrznego siodła od proponowanego cięcia, bezpieczny bypass, globalne maksimum na pionie, transport fazy, niezerowa prędkość fazy po krzywej H=0. Dostarczamy konstrukcję modelu referencyjnego oraz argument dolnej granicy, przy jednostajnej asymptotyce macierzowej opisanej w §4. W szczególności wniosek o dokładnej granicy pozostaje zależny od niezależnej weryfikacji tej asymptotyki, literalnych skoków i dopasowania Airy'ego. Sam skrypt nie zamyka tych wejść.

Wcześniejszy ścisły skończony świadek T_{97,264}(g;9/8)<0 i m_g(97)>=265 pozostaje w [witness.py](witness.py) noty I. Nie jest dowodem liminf.

## 2. Zwarta parametryzacja (M3)

Z 2uR=kappa, b²=2-kappa+2au, R=sqrt(a²+b²), u=a-tau, wynika
\[
b^2(1+2u/(R+a))=2.
\]
Wprowadzamy q=b/a, eta=u/a, zeta=(w-a)/b. Wtedy
\[
b^2=\frac{2}{1+2\eta/(\sqrt{1+q^2}+1)},\quad
\varphi_\zeta=2b^2(1+\eta/(1+q\zeta))\sqrt{1+\zeta^2}.
\]
Dla kappa>=3.0615, tau>=0 mamy A_*=a/b>=0.99, 0<eta<=1, 1<=b²<=2. **Korekta względem skrótowego opisu z rozmowy:** przy kappa bliskim kappa_* występuje A_*<1; nie wolno przyjmować q<=1. Wystarcza zwarty prostokąt 0<=q<=100/99, 0<=eta<=1. W jego granicznych punktach q=0 lub eta=0 faza referencyjna nadal jest regularna w otoczeniu używanego konturu. Biegun -1/q leży na lewo od -0.99. Nie ma go na przykład w pasie Re zeta>=-1/4. Cięcie, soczewki i otoczenia końców projektujemy w tym pasie. Współrzędna zeta zapewnia nieruchome końce ±i, a skala b pozostaje ograniczona z obu stron.

Nie należy wnioskować o jednostajności RHP z samej zwartości parametrów. Trzeba pokazać wspólną geometrię i osłony skoków również przy granicach q eta=0, gdzie cięcie prostuje się do pionu, a przy q=0 biegun odchodzi do nieskończoności. Poniżej dajemy właściwe lokalne i globalne skalarnie dane.

## 3. Geometria referencyjna

Z=√(1+zeta²), na prawej stronie wybieramy Re Z>0. Przy zeta=iy, |y|<1,
\[
\Re\varphi(iy)=-2b^2\eta q\int_y^1
  \frac{s\sqrt{1-s^2}}{1+q^2s^2}\,ds .
\]
Wzór jest poprawny także dla -1<y<0 (część rzeczywista jest parzysta). Na prawo od pionu dla x>=0, |y|<1, Re phi rośnie ściśle z x: rzeczywista część 1+eta/(1+q zeta) jest dodatnia, a jej część urojona ma znak przeciwny do Im Z. Przy eta q>0 prawy łuk poziomicy Re phi=0 jest jednoznacznym wykresem x=x(y)>0, kończy się w ±i. Przy eta q=0 łuk jest odcinkiem pionowym. Ograniczenia separacji w obu skryptach pozwalają wybrać kontur perturbacji na prawo od tego łuku; na zwartych rodzinach parametrów mamy dodatni zapas odległości. Lokalnie po lewej stronie łuku używamy analitycznej kontynuacji prawej fazy, a nie podstawienia niezależnie wybranej gałęzi pierwiastka. Na wnętrzu łuku gradient fazy jest niezerowy. Łuk leży w prawej półpłaszczyźnie względem bieguna w w=0.

Na pionach zeta=iy, y>1, prawa gałąź ma Z=i√(y²-1), a zatem
\[
\Re\varphi(iy)=-2b^2\int_1^y
 (1+\eta/(1+q^2s^2))\sqrt{s^2-1}\,ds
 \le-2\int_1^y\sqrt{s^2-1}\,ds .
\]
Dolny ogon jest sprzężony. Poza otoczeniem końca uzyskujemy ścisły i jednostajny zanik, na nieskończonym ogonie kwadratowy. W oknie końca:
\[
\varphi(i+z)=\frac43 b^2
 (1+\eta/(1+iq))\sqrt{2i}\,z^{3/2}(1+O(z)).
\]
Współczynnik jest jednostajnie niezerowy; reszta jest jednostajna na małym dysku, oddalonym od -1/q. Analogicznie przy -i.

Sprawdzenie okresu: całka phi_zeta po prawym brzegu od -i do i wynosi 2pi i. Istotnie
\[
\int_{-1}^1\frac{\sqrt{1-y^2}}{1+q^2y^2}dy
=\frac{\pi}{\sqrt{1+q^2}+1},
\]
a równanie dla b² daje dokładnie właściwy czynnik. Jest to zgodne z G(w)=log w+O(1/w) oraz całkowitym p. Usunięcie bieguna G' w w=0 wymaga lewej gałęzi T(0)=-R, jak w nocie I. Nie zastępujemy jej prawą.

## 4. Model RHP i osłona jądra (M1–M2, projekt analityczny)

Dokładna waga momentów jest e^{-pV(w)} z V=kappa log w-w²+2tau w, a p,m są całkowite. Nie ma dodatkowego zależnego od w prefaktora. Ortogonalność jest biliniowa, nie hermitowska. Deformacja pionu na cięcie z ogonami zachowuje momenty, o ile droga pozostaje na prawo od 0; oryginalna waga jest analityczna poza tym punktem i ma gaussowski zanik na pionach. Referencyjne wyznaczniki są niezerowe dzięki gaussowskim znakom.

Niech Y będzie zwykłą macierzą wielomianu monicznego i jego transformaty Cauchy'ego, z prawym skokiem J_Y=(1,e^{-pV};0,1), znormalizowaną przez diag(w^p,w^{-p}) przy nieskończoności. Po g-transformacji z G'=(V'+phi')/2 i ell taką, aby phi=2G-V-ell na prawej stronie cięcia, na cięciu w orientacji w górę (plus po lewej) otrzymujemy
\[
J_U=\begin{pmatrix}e^{p\phi_R}&1\\0&e^{-p\phi_R}\end{pmatrix},
\quad G_R+G_L=V+\ell.
\]
Jest to skok po uwzględnieniu właściwych wartości brzegowych; phi_R=G_R-G_L. Faktoryzacja jest dokładna:
\[
J_U=L(e^{-p\phi_R})J_0 L(e^{p\phi_R}),
\quad L(z)=\begin{pmatrix}1&0\\z&1\end{pmatrix},
\quad J_0=\begin{pmatrix}0&1\\-1&0\end{pmatrix}.
\]
Na prawej soczewce potrzebne jest Re phi_R>0, na lewej Re kontynuowanej phi_R<0. Poza dyskami końcowymi znaki uzyskujemy z gradientu i monotoniczności z §3; pionowe ogony mają skok górnotrójkątny z zanikającym wykładnikiem e^{p phi}. Przy końcach faza ma zwykły wykładnik 3/2, co daje lokalną współrzędną Airy'ego. Należy w szczególności dopasować orientację promieni lokalnych, literalne stałe macierze skoków, fazy i prefaktor do powyższej faktoryzacji (nie tylko rząd zera). Na granicy dysku promień może być ustalony w zmiennej zeta. Standardowa konstrukcja przewiduje błąd O(1/p) tam i wykładniczy zanik na pozostałych łukach. Po przeskalowaniu w zeta, a nie przy zamrożonym w, potrzebujemy wspólnej normy operatorów Cauchy'ego na rodzinie konturów, w tym końców i parametrów granicznych.

Przy poprawnym dopasowaniu lokalnych modeli uzyskujemy
\[
U=E N,\qquad E=I+O(p^{-1})
\]
na znormalizowanym konturze zaburzenia, razem z pochodnymi poza skokami i osłonami ogonów. Dla jednostkowego prefaktora w modelu globalnym
\[
N=\begin{pmatrix}\cosh\gamma&-i\sinh\gamma\\
 i\sinh\gamma&\cosh\gamma\end{pmatrix},\qquad
\gamma(\zeta)=\tfrac14\log\frac{\zeta-i}{\zeta+i},
\]
z gałęzią dostosowaną do orientacji i cięcia (dopuszczalna zmiana stałego gauge). Normalizacja affine może wprowadzać stałą diagonalną macierz; wspólny czynnik o wyznaczniku 1 nie zmienia determinantów dwóch kolumn.

Dokładna reprezentacja Christoffela–Darboux po g-normalizacji daje
\[
\widetilde K(w,z)=\frac{\det[U_1(w),U_1(z)]}{z-w}
\]
z globalnym znakiem określonym przez konwencję CD; należy zachować ten sam znak w definicji Z_p niżej. Pozorna osobliwość przy w=z jest usuwalna, a na przekątnej potrzebna jest osłona pochodnej. W zmiennej zeta mianownik wnosi czynnik 1/b, który kasuje się z Jacobianem b przy całkowaniu. Kontur zaburzenia jest oddalony od końców i soczewek. Jeśli powyższa jednostajna mała norma i jej pochodna zostaną zweryfikowane, jądro ma jednostajną osłonę, również na przekątnej i dalekich pionowych ogonach; wystarcza osłona wielomianowa w wysokości. Przy zwykłej osłonie O(1/p) błędy są małe także w oknach siodłowych o promieniu p^{-1/2} log p.

**Granica audytu M1–M2:** powyżej zapisano projekt standardowej konstrukcji i dokładny skok. Skrypty nie sprawdzają lokalnych macierzy Airy'ego, norm operatora Cauchy'ego, współczynników przy nieskończoności ani pochodnych E. Nie wolno oznaczać pełnego twierdzenia jako certyfikowanego przez te skrypty. W dalszej części używamy tej asymptotyki jako jawnego wejścia A-RHP.

## 5. Dokładna faza i nowy certyfikat

Wygodna funkcja pierwotna (na prawej stronie):
\[
v=(w-a+T(w))/b,\qquad q_0=b/(R+a),
\]
\[
\varphi(w)=(w-a+2u)T(w)+(2-\kappa)\log v+
\kappa\log((v-q_0)/(1+q_0v))-i\pi .
\]
Sprawdzenie: różniczkowanie daje 2(1+u/w)T(w); przy w=a+ib, v=i i (v-q_0)/(1+q_0v)=i, więc phi=0. Wybieramy ciągłe logarytmy z tymi wartościami. Dla kappa=3.0616, tau=0 używamy bypassu X=1.2 do wysokości y0=0.6 i pionu c=1.13939 od tej wysokości, ze sprzężonym dołem.

**Odtworzenie certyfikatu:** [dual_gauss_phase_30616.py](dual_gauss_phase_30616.py), mpmath 1.3.0, iv.dps=45. Uruchomiony ponownie z włączonymi asercjami:
- 4 zaakceptowane komórki centralnego pionu; górna granica -0.02666080458;
- 21306 komórek zewnętrznego pionu do y=2; górna granica -0.0000100016189552;
- łącznik: górna granica -0.23635011523;
- dodatnie skalowane marginesy separacji 0.0277775287 oraz 0.00433726468;
- PASS dla stałych transportu i kwadratowego ogona.

Użyto bezpośrednich osłon przedziałowych funkcji pierwotnej, nie kwadratury punktowej. Transport opiera się na tożsamościach z §§5.2–5.4 noty I, z poprawionym zakresem A_*=a/b>=0.99, 0<U=u/b<=A_*, d_C między 0.096 a 0.097, d_X<0.155. Koszty pochodnej w A i tau porównujemy z literalnymi dolnymi granicami z kodu. W oszacowaniu separacji przy A_*<1 uwzględniamy możliwą stratę d(A_*+1/A_*-2). Dla fazy znormalizowanej przez b² zachowany jest zapas na ruchomym konturze; ponieważ b²>=1 i b_0²<1.1, otrzymujemy Re S<-9e-6 dla kappa>=3.0616, tau>=0. To daje warunkowe limsup <=3.0616 przy A-RHP.

## 6. Certyfikat dokładnego progu i maksimum na pionie

Przy tau=0:
\[
(w+a)T(w)=w²/2,\qquad
P(w)=3w^4/4+(2-\kappa)w²+2ab²w+\kappa²/4=0.
\]
[dual_gauss_critical_saddle.py](dual_gauss_critical_saddle.py) weryfikuje pierwiastek przez kontrakcję w dysku zespolonym na całej karcie [3.0615,3.0616]. Punkty obliczone numerycznie służą tylko do zaproponowania centrów; kryterium kontrakcji i przynależność do wspólnego dysku są przedziałowe. Sprawdza także d=Re w_*-a>0, Im w_*>0 oraz odrzuca niewłaściwy znak równania przed podniesieniem do kwadratu.

Odtworzony przebieg, mp.dps=70, iv.dps=55:
\[
H(3.0615287589)>5.9537\cdot10^{-12},\qquad
H(3.0615287590)<-2.2512\cdot10^{-11}.
\]
To są osłony w odpowiednich kierunkach, nie deklarowana liczba dokładnych cyfr granicy m/r. Na podzielonej karcie sprawdza Re partial_kappa S<-0.27, Re partial_tau S<-0.45. Stąd jednoznaczne przejście skalarne H=0. Weryfikacja fazy i stałych nie rozstrzyga dominacji macierzowej.

Niech x=Re w_*, d=x-a, s=Re T(x+iy), u=a-tau. Z kwadratu T wynika dokładnie
\[
y²=b²s²/(s²-d²)-s² .
\]
Prawa strona jest ściśle malejąca w s>d, więc s maleje z y. Dla y>0
\[
\partial_y\Re S(x+iy)=\frac{y}{s(x²+y²)}G(s),
\quad G=(s-2d)(x²+y²)+2u(s²-dx).
\]
Przedziałowo sprawdzono x>4d, co przez ciągłość obowiązuje także dla tau bliskiego 0. Dla s<=2d mamy G<0 (drugi składnik ujemny); dla s>=√(dx) mamy G>0. W przedziale między nimi
\[
G'=x²-3s²+4ds+4us+
 b²\frac{s^4-3d²s²+4d^3s}{(s²-d²)^2}>0 .
\]
Pierwszy składnik x²-3s² jest dodatni dzięki x>4d, a licznik ostatniego składnika jest dodatni dla s>=2d. Zatem siodło stanowi jedyne ścisłe maksimum na górnym pionie. Jest niezdegenerowane: pochodna druga w y jest ujemna. Ścisły bypass jest sprawdzony przez 20 komórek w kappa i 64 przedziały wysokości każdej komórki (oraz łączniki). Nie trzeba przyjmować, że każdy pierwiastek kwartetu jest użytecznym siodłem.

Dla każdego ustalonego kappa>kappa_* wystarczająco bliskiego kappa_* wybieramy c=Re w_*(kappa,0) jako zewnętrzny pion i wcześniejszy bypass. Mamy H<0 i globalny zapas na tym konturze. Przez sprawdzone przedziały parametrów konturu transport z §5 działa z tym samym znakiem dla większych kappa i wszystkich tau>=0. Dla dolnego wniosku wystarcza mała dodatnia tau, gdzie nieosobliwość siodła i wszystkie ścisłe lokalne nierówności przechodzą przez ciągłość.

## 7. Implikacja górnej granicy

Z dokładnej tożsamości Fredholma (nota I §6), A-RHP i ujemnej fazy na konturze:
\[
\left|\frac{T_{p,m}(g;t)}{T_{p,m}(e^{-t²};t)}-1\right|
\le \sum_{h\ge1}\frac{h^{h/2}}{h!}(C e^{-cp})^h
=O(e^{-cp}).
\]
Miarę bezwzględną kontrolujemy przez zapas i zanik kwadratowy. Normalizacja w zeta jest niezbędna do jednostajności stałych. Dla każdego ustalonego kappa_0>kappa_* z małego prawego otoczenia, osłona dotyczy kappa>=kappa_0 i tau>=0. To daje ścisłe znaki dla wszystkich dostatecznie dużych p.

**Domknięcie p ograniczone, z rachunkiem bez RHP.** Wracamy do nieskalowanej wagi z^{-m}exp(z²/4-tz). Wybieramy pion z=c+iy, gdzie c=t+sqrt(t²+2m), więc c/2-t=m/c i c²>=2m. Zmiana bazy jednomianów z^j na ((z-c)/i)^j jest odwracalna. Po wyłączeniu wspólnej wartości wagi przy c znormalizowana waga referencyjna w y wynosi
\[
e^{-y²/4}(1+y²/c²)^{-m/2}
\exp\{im(y/c-\arctan(y/c))\}.
\]
Dla ustalonego p i m→∞ znormalizowane momenty (do 2p-2) są jednostajnie w t>=0 bliskie momentom dodatniej wagi exp[-(1/4+m/(2c²))y²]. Dowód: na każdym ustalonym |y|<=B błąd logarytmu modułu jest O(m y^4/c^4)=O_B(1/m), a fazy O(m|y|³/c³)=O_B(m^{-1/2}); na ogonie obie wagi mają wspólną majorantę e^{-y²/4}. Macierze Grama tych dodatnich wag mają wspólny dodatni zapas dla p ograniczonego, gdyż parametr w wykładniku należy do [1/4,1/2]. Druga waga wnosi dodatkowy czynnik 2^{-1/2}exp[-(c+iy)²/8], którego moduł po pomnożeniu przez referencję jest <=2^{-1/2}exp(-c²/8)exp(-y²/8). Stąd norma poprawki jest O_p(exp(-m/4)), a względny wyznacznik jest dodatni od pewnego m, jednostajnie w t. Znaki w zmianie zespolonej bazy nie przeszkadzają: porównujemy ilorazy wyznaczników oryginalnej pełnej i referencyjnej macierzy. Referencyjne podpisane znaki są dodatnie. To niezależnie uzupełnia zakres p ograniczone w M3.

Bierzemy m=ceil(kappa_0 r). Dla wszystkich p<=r stosujemy albo A-RHP, albo argument p ograniczone. Kryterium wrońskianowe daje m_g(r)<=m od pewnego r. Zmniejszając kappa_0 do kappa_* otrzymujemy warunkowo limsup m_g(r)/r<=kappa_*.

## 8. Dwa sprzężone siodła i dolna granica

Przy kappa nieco mniejszym od kappa_* mamy H(kappa,0)>0. Niech w_*(kappa,tau) oznacza lokalną kontynuację siodła; jest nieosobliwa. Z Re partial_tau S<0 i twierdzenia o funkcji uwikłanej istnieje dodatnia krzywa tau_c(kappa), gdzie Re S(w_*)=0. Lokalizacja siodeł, izolacja maksimum i separacja od konturu referencyjnego pozostają prawdziwe w małym otoczeniu przejścia. Na zewnętrznym pionie stosujemy lokalną analizę Gaussa w oknach p^{-1/2} log p; poza oknami wykorzystujemy ścisły spadek fazy. Ustalona mała odległość od przejścia jest wybierana przed p→∞.

Niech Z_p będzie podpisaną całką pierwszego współczynnika Fredholma z górnego okna, bez minusa przed pierwszą poprawką. Przy A-RHP, zwykłej analizie siodła oraz niezerowej diagonalnej wartości modelowego jądra:
\[
Z_p=p^{-1/2}A(\kappa,\tau)e^{pS(w_*)}(1+O(p^{-c})),
\]
gdzie A jest gładka i niezerowa na ustalonej małej karcie, a c>0; przyjmujemy orientację pionu w górę i czynnik 2^{-1/2}dw/(2pi i) z wagi. Amplituda zależy od krzywizny S, diagonalnego jądra N i orientacji. Dolne okno daje sprzężoną wartość (współczynniki momentów są rzeczywiste i uwzględniamy odwrócenie orientacji pod sprzężeniem). Potrzebna jest jednostajna względna asymptotyka Z_p, w tym gaussowski współczynnik i gładkość jego fazy; nie wystarczy samo ograniczenie modułu przez exp(p Re S).

Przy |Z_p| rzędu 1 łączna bezwzględna masa obu okien jest O(1), ponieważ maksimum jest niezdegenerowane, a amplituda diagonalna nie znika. Dla każdego ustalonego h, h>=3, w co najmniej jednym oknie mamy co najmniej dwa węzły. Po normalizacji jądro zbiega w oknach do wartości w siodłach, również gdy oba argumenty zlewają się, przez osłonę przekątnej z A-RHP. W granicy taki wyznacznik ma dwa równe wiersze. Zatem wkłady h>=3 dążą do zera. Aby nie pomylić granicy dla każdego h z sumą wszystkich h<=p, stosujemy dominujący szereg Hadamarda h^{h/2}C^h/h!, który jest sumowalny. Wkład dwóch węzłów z jednego okna również zanika. Zostaje
\[
\frac{T_{p,m}(g;t)}{T_{p,m}(e^{-t²};t)}
=1-2\Re Z_p+(1-\rho)|Z_p|²+o(1).
\]
Ten rachunek wymaga wszystkich wskazanych osłon A-RHP i jednostajnej lokalnej asymptotyki, nie jest osobną asercją z certyfikatu.

### Sprzężenie rho

W jednostkowej zmiennej zeta jądro modelowe jest proporcjonalne do i sinh(gamma(z)-gamma(w))/(z-w); na przekątnej jest proporcjonalne do i gamma'(w). Stały znak i czynnik skali nie wpływają na iloraz sprzężenia. Przy zeta_* i sprzężonej zeta_* mamy gamma(bar zeta)=-overline{gamma(zeta)} w odpowiednich gałęziach; gamma'=i/(2(zeta²+1)). Niech r_1=|zeta_*-i|, r_2=|zeta_*+i|, y=Im zeta_*>0. Ponieważ sinh(2 Re gamma)=(r_1-r_2)/(2√(r_1r_2)), a r_2²-r_1²=4y, dostajemy
\[
\rho=\frac{K_N(w_*,\overline{w_*})K_N(\overline{w_*},w_*)}
{K_N(w_*,w_*)K_N(\overline{w_*},\overline{w_*})}
=\frac{4r_1r_2}{(r_1+r_2)^2}.
\]
Skrypt sprawdził przedział (0.2064659,0.2065522) na karcie tau=0. Przy przejściu do małego tau>0 potrzebujemy jedynie rho>0.19, co wynika z ciągłości. W szczególności górne i dolne jądro są niezerowe na przekątnej.

## 9. Sterowanie modułem i całkowitą liczbą całkowań

Dla kappa poniżej progu w ustalonym małym otoczeniu wybieramy ruchomy czas
\[
\tau_p(\kappa)=\tau_c(\kappa)+O(\log p/p).
\]
Rozwiązujemy dokładnie równanie modułu **wiodącej asymptotycznej amplitudy**:
\[
p\Re S(w_*(\kappa,\tau_p))-\tfrac12\log p+
\log|A(\kappa,\tau_p)|=0 .
\]
Jednoznaczność w tym oknie wynika z Re partial_tau S<0 i gładkości A. Właściwy Z_p ma wtedy moduł 1+o(1); nie potrzeba dowodzić dokładnej równości |Z_p|=1 dla skończonego p. Czas pozostaje dodatni dla dużych p. Równanie jest gładkie względem kappa i tau_p-tau_c=O(log p/p) także w C¹ dzięki uwikłaniu. Nie używamy różniczkowania nieznanego błędu o(1).

Niech Theta(kappa)=Im S(w_*(kappa,tau_c(kappa))). Przy w_* pochodna względem w znika. Wspólne tożsamości fazy:
\[
L=\partial_\tau S=-2T(w_*),\qquad
K=\partial_\kappa S=\log\frac{v-q_0}{v(1+q_0v)},\quad
\Theta'=\Im(K-L\Re K/\Re L).
\]
Logarytm wybieramy przez ciągłą kontynuację od górnego końca, gdzie iloraz jest 1; sprawdzenie gałęzi w używanym oknie jest częścią audytu fazy. Na karcie tau=0 skrypt weryfikuje 0.2961058<Theta'<0.3015402 w sensie pochodnej po poziomicy Re S=const (na samym przejściu jest to właściwa Theta'). Przez ciągłość przy dostatecznie bliskim przejściu wystarcza 0.27<Theta'<0.33.

Wzrost m o 1 przy ustalonym p oznacza wzrost kappa o 1/p. Różnica faz wiodących p Im S(w_*(kappa,tau_p))+arg A między sąsiednimi poziomami wynosi Theta'(kappa)+o(1). Uzasadnienie: gładka wiodąca amplituda i C¹ kontrola przesunięcia czasu dają błąd O(log p/p) dla różnicy, a jednostajny błąd Z_p=o(1) daje o(1) dla fazy (mod 2pi). Nie potrzebujemy założenia o ekwidystrybucji liczb całkowitych.

Wystarcza blok 27 kolejnych liczb m od floor(kappa_0 p), gdzie kappa_0 jest dowolną ustaloną wartością dostatecznie bliską kappa_* od dołu. Dwadzieścia sześć przyrostów z dolną granicą 0.27 daje ponad 2pi, a maksymalny przyrost z zapasem <0.35. W jednym z tych poziomów |arg Z_p|<=0.35+o(1). Przy rho>0.19 i module 1+o(1):
\[
1-2\Re Z_p+(1-\rho)|Z_p|²
\le 2-0.19-2\cos(0.35)+o(1)<-0.067+o(1).
\]
Ścisły zapas daje ujemny podpisany wrońskian dla dostatecznie dużego p. Dziedziczenie RR przez całkowanie wyklucza wszystkie m niższe od poziomu świadka. Otrzymujemy m_g(p)>=floor(kappa_0 p) i liminf>=kappa_0. Ponieważ można przybliżać kappa_* dowolnie od dołu, liminf>=kappa_*.

Łącznie z §7 otrzymujemy proponowaną dokładną granicę, warunkową względem A-RHP oraz wskazanej lokalnej jednostajnej asymptotyki siodłowej. Argument całkowitości i zsumowania Fredholma nie opiera się na dodatniości samej amplitudy ani na przyjęciu znaku samego śladu.

## 10. Reprodukcja i lista audytowa

Ponownie wykonano oba skrypty (Python, mpmath 1.3.0, asercje włączone), z wynikiem PASS:
- python dual_gauss_phase_30616.py — SHA256 46de8b4596949fa5a4112993156e679eb35d9a2e0e76edd3e456e922239fc74a
- python dual_gauss_critical_saddle.py — SHA256 193b4d4e5a467a97f151b471f3fdab500c02e5a6e153873d34089fa4de1d4074

Pliki są oryginałami z rozmowy; wartości SHA256 z lokalnych plików, tożsamość zawartości przesłanej na gałąź sprawdzona przez hashe blob Git. Nie jest to niezależny certyfikat implementacji arytmetyki mpmath.

Do audytu w pierwszej kolejności:
1. Znormalizowane g i dokładne skoki U na obu brzegach i ogonach, znak gałęzi oraz dopasowanie czterech lokalnych promieni Airy'ego z właściwym prefaktorem.
2. Jednostajne osłony Cauchy'ego, U i U' po kompaktacji, z uwzględnieniem zeta→∞ i q→0, oraz brak innych wkładów konturowych.
3. Dokładny znak CD, gaussowski prefaktor Z_p, jednostajność względnej asymptotyki dwóch siodeł oraz legalność sumowania całej serii Fredholma.
4. Transport dla kappa>kappa_* dowolnie blisko z prawej; sprawdzić wszystkie przedziałowe stałe i ich analityczne wykorzystanie.
5. Jednoznaczność fazy logarytmu i wybór całkowitego m przy ruchomym czasie.
6. Błąd o(1) ma być jednostajny na lokalnej karcie po ustawieniu modułu; zachować dosłowną podpisaną całkę.

Nie zmieniamy wcześniejszych twierdzeń, Lean ani CI. Po audycie można rozważyć dowolne lambda>1, a następnie większą liczbę biegunów. Nie zakładamy, że pierwszy duet automatycznie determinuje granicę w wielobiegunowym modelu.
