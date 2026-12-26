# Λ.H5. Audyt założeń i zależności w rozdziałach I–VI

**Zakres i data.** 26 grudnia 2026. Punktem odniesienia jest [wersja 579d057](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/tree/579d05758fc9b8c426e58b168a69ec789d15b744/papers/lambda-theory), siedem tekstów wraz z IIIb i sześć skryptów. Raport odróżnia kontrolę analityczną, sprawdzenie źródeł oraz powtórzenie testów. Obejmuje także osobne rachunki symboliczne na końcu. Jest to drugi przegląd w projekcie. Formalizacja Lean, recenzja zewnętrzna i ocena pierwszeństwa wymagają osobnych świadectw.

## Wniosek

W żadnym z dowodów **równoważności** w IV i VI nie znalazłem założenia RH ukrytego w użyciu iloczynu, deformacji konturu, szeregu residuów, nierówności znakowej ani przejścia granicznego. Kierunki rozpoczynające się od RH wprost korzystają z niej jako hipotezy implikacji. Ich odwrócenie wymaga osobnego twierdzenia, którego te teksty nie dostarczają. Nie można uznać F9 za dowód RH na podstawie skończonych testów. W pierwotnej wersji I §4 trzeba uściślić przesłankę transferu znaku na domknięty przedział. Poniżej podaję dokładną naprawę.

| Rozdział | Sprawdzone wejście | Gdzie kończy się uzasadniony zakres |
|---|---|---|
| [I](LAMBDA_I.md) | Rachunek na pokryciu, całkowanie, pełna suma theta i jej parzystość | Dla rzędu 2 klasyfikacja zer dotyczy $x>0$. Na całym domkniętym przedziale obowiązuje doprecyzowanie z §1 poniżej. |
| [II](LAMBDA_II.md) | Definicje R5, parzystość z I, Cauchy, inwersja Fouriera, skończone przekroje operatorów | Znak na rzeczywistym ogonie i brak zer w sektorach z podaną normą. Wniosek nie obejmuje wyznaczników DNR przez samo podstawienie. |
| [III](LAMBDA_III.md) | Reguła łańcuchowa, silnie opadające, Desnanot–Jacobi, Cauchy–Binet | Faktoryzacja Laxa jest lokalna lub formalna. Kongruencja zawiera poprawkę zależną od jądra. |
| [IIIb](LAMBDA_IIIb.md) | I §§2,3,5–7, granice bloków, zbieżność zdominowana | Wyłączone są całkowite $2\alpha$. W twierdzeniu 3 wyjątki dodatkowe zależą od pary $(k,r)$. |
| [IV](LAMBDA_IV.md) | Funkcja $\xi$, klasyczny pas zer, Stirling i faktoryzacja Hadamarda | Indeks ujemny w (9) liczy różne pary zer $F$. Położenie wszystkich zer na osi rzeczywistej wymaga dodatniej półokreśloności w każdym wymiarze. |
| [V](LAMBDA_V.md) | I §2 i §3, II §2, tożsamość Tody, zbieżne majoranty i metoda siodła | Jednoczesny wzrost obu indeksów na ogonie dla $c_*<1/2$. Stałe wejściowe w twierdzeniu nie są wyznaczone liczbowo. |
| [VI](LAMBDA_VI.md) | II (5), IV §1, Jacobi, filtr różnicowy, warunkowo w §4 jedna para na pierwszym okręgu | Dla wszystkich kolumn brakuje dowodu punktu 2 albo 3 w twierdzeniu 1. Skończony zakres liczbowy korzysta z twierdzenia Platta i Trudgiana. |

## 1. Korekty i warunki brzegowe

**I §4, wniosek 2.** W wersji bazowej dodatniość na $[a,\infty)$ i w samym zerze nie dostarcza dodatniego minimum na $[0,a]$. Poprawne założenie przy $m\ge2r-2$ brzmi następująco. Dla rzeczywistego $\lambda_0$ żądamy ścisłego znaku każdego $T_{j,m}$ dla $j\le r$ także na **całym** $[0,a]$. Wtedy wszystkie potrzebne pochodne mają rząd co najwyżej $m$. Przy pełnej $\Theta$ są ciągłe wzdłuż spirali aż do zera, jednostajnie na zwartych zbiorach parametrów. Twierdzenie o minimum i ciągłość ilorazów na zwartym fragmencie dają żądane otoczenie po przecięciu z otoczeniem dla ogona.

Dla ilustracji potrzeby tej przesłanki w klasie z I §2 weźmy $\lambda=1$, $m=r=2$ i

$$
\ell(t)=-t^2-70t+50te^{-t},\qquad g(t)=e^{\ell(t)},\qquad f(t)=g''(t).
$$

Na $t\ge0$ mamy $\ell'\le-20$ i $\ell''=-2+50(t-2)e^{-t}\ge-102$. Stąd $f=g((\ell')^2+\ell'')>0$, wszystkie momenty istnieją, a $I^2f=g$ przez zanik $g,g'$ w nieskończoności. Wtedy $T_{2,2}=-g^2\ell''$ jest dodatni w zerze i na $[5,\infty)$, lecz ujemny w $3$. Użyliśmy $e^3<25$, $e^5>75$ i malejącej funkcji $(t-2)e^{-t}$ dla $t>3$. Ten przykład dotyczy ogólnego argumentu z ciągłości. Nie orzeka o wystąpieniu takiej zmiany dla pełnej theta.

**Uściślenia przy odtwarzaniu dowodów.**

- I §2. Ograniczoność $f$ przy zerze daje wskazaną granicę całkom $G_m$ dla $m\ge1$. Dla samego $G_0$ trzeba znać granicę $f(0^+)$, co zachodzi dla $\Theta$. W I §6 asymptotyka $L'$ i $L''$ pochodzi z analitycznej asymptotyki $\Theta(z)$ poprzedzającej (3) i oszacowań Cauchy’ego. Samo (3) przy $m=0$ jest tożsamością.
- IIIb §2. Przyjmujemy $0\le m\le k$ z twierdzenia 1. Właśnie wtedy $s>2m$. Dla większych $m$ potrzebny jest podział z §4.
- IV §4. Formuła dla wrońskianów po przejściu do $(f_j/f_0)'$ dotyczy zwykłych wrońskianów. Po wprowadzeniu orientacji $(-1)^{\binom n2}$ z obu stron pojawia się jeszcze czynnik $(-1)^j$ przy przejściu z rozmiaru $j+1$ do $j$. Argument Rolle’a używa wyłącznie ich niezerowości.
- Skrypt IV w wersji bazowej, inaczej niż pozostała piątka, dopuszczał opcję optymalizacji wyłączającą asercje. Do audytu uruchomiono wszystkie skrypty z aktywnymi asercjami. Wymagany warunek dla ponownego testu to aktywne `__debug__`.

## 2. Kontrola rachunków analitycznych

### I i IIIb. Od całki do znaku

Na pokryciu logarytmicznym $\gamma(x)^\lambda=x$. W szczególności podstawienie nie upoważnia do liczenia ogona po nieruchomej osi $t>0$ dla $\Im\lambda\ne0$. Długość części spirali do punktu $y$ jest równa $|\nu|y^{\Re\nu}/\Re\nu$. To uzasadnia oszacowanie wielokrotnej całki wartości bezwzględnych wymagane przy zmianie kolejności. Skalowanie $h=\gamma'(x)/(4\sqrt q)$ daje $h^2(\log G_m)''\to-1$. Znikanie wyższych wyrazów w I §3 odnosi się do każdego ustalonego wielowskaźnika. Jednostajność w rosnącym rzędzie pojawia się osobno w V.

Sprawdziłem czynnik $1/16$ w $(J''-J)/16$ po zsumowaniu indeksów dodatnich i ujemnych. Przy $D=q\partial_q$ dwa i cztery różniczkowania pierwszego składnika dają dokładnie (4). Rekurencja $P_{k+1}=z(P_k-P_k')$ daje dodatnie współczynniki po przesunięciu o 9 do rzędu 5. W oszacowaniu ogona $2q_0/(2q_0-3)<2$ i $z\ge25$ dają czynnik $(2/25)^i$ przy różniczkowaniu części wymiernej. Cztery ścisłe marginesy są dodatnie po dodaniu obu błędów po $0.002$. Wzór na $K(x)$ z I (6) wymaga jedynie $L'(x)<0$ dla $x>0$ i ciągłości. Monotoniczności samego $K$ ani jednoznaczności jego poziomic nie zakładamy.

W I §7 pochodne $G=I^bf$ potrzebne dla zlewania węzłów są ciągłe do rzędu $h+\ell-2\le b+k$ dla wskazanych $b,\ell$. Niezależność pierwszych $\ell$ wierszy w zerze wraz z rozpinaniem przestrzeni przez $V(v)$ daje wybór pozostałych węzłów z niezerowym wyznacznikiem. Dopiero po tej weryfikacji całka o stałym znaku jest ściśle niezerowa. W IIIb §4 drugi blok zaczyna się przy $l=\lfloor(m+k)/2\rfloor+1$. Graniczne skalowanie mnoży wyznacznik przez $t^{n(2l+n-1-s)}$. Dla dwóch miejsc w drugim bloku znak zależy od czynnika $s-2l<0$. Dla jednego z dwóch ostatnich poziomów całkowania i jednego miejsca otrzymujemy w obu przypadkach znak $(-1)^{r-k+1}$. Nie można ominąć przypadku zerowego pierwszego bloku. Funkcja pomocnicza jest holomorficzna w $\Re\alpha>0$ i ma dodatnią granicę po przejściu z $\alpha$ do nieskończoności. Przy $k=0$ zwartość sama nie wystarcza. Przedziały po obu stronach maksimum z §4 mają masy ograniczone od dołu, bo $-U_z''$ na nich jest porównywalne z $z/a_z$, a poza nimi wklęsłość ogranicza ogon. Ponieważ $v h_z/a_z\to\infty$, iloraz momentów w (5) rozbiega się i dominacja identycznej permutacji wyklucza skupianie się zer przy $0^+$. Przeliczalna suma skończonych zbiorów wyjątków daje deklarowany zakres.

### II i III. Kongruencja i poprawka

Podstawienie $y=\pi e^{4t}$ i rekurencja $\Gamma(9/4,z)=(5/4)\Gamma(5/4,z)+z^{5/4}e^{-z}$ dają współczynnik $-H(pY)/4$ w II §2. Przy mnożeniu przez $e^{-aQ_1Q_2}$ rozkład wykładnika jest dokładny, bo $b^2-b(Q_1+Q_2)-(Q_1-b)(Q_2-b)=-Q_1Q_2$. Norma wiersza operatorów wynika z izometrii $V$ i kompresji każdego nieujemnego wykładnika potęgi przesunięcia wstecznego. Używa się normy całego wiersza, więc nie pojawia się mnożnik liczby składników. Transpozycja algebraiczna zachowuje normę spektralną. Przy $p\ge1$ mamy $p h_*(pd)\le h_*(d)$. Stąd w (4) pierwsza suma dotyczy wagi $p$, a w oszacowaniu dla $\Phi$ wagi $p^2$. Warunki $d\ge3/4$ i $d\ge7/4$ wystarczają. Przejście od niezerowości do znaku działa na rzeczywistej drodze macierzy.

W II §5 obrót konturu dotyczy $s\mathcal P(s)$, bo $U$ ma zanik na obu końcach. $P$ przy zerze ma granicę $C_*>0$, co daje biegun $\mathcal P$ w zerze. Wzór na wyznacznik z miarą zespoloną zawiera kwadrat Vandermonde’a. Nie daje dodatniej miary Grama. W III §2 najwyższa potęga $q$ wynosi co najwyżej $(r-1)^2$, a równość wymaga $fEf\ne0$. Przy $M=d$ suma po orbicie odejmuje wyraz najwyższej potęgi, który trzeba przywrócić. W §3 iloczyn dwóch silni opadających daje dodatkowy wyraz $qm_1$ już we wpisie $(1,1)$. Przy rzeczywistym $f$ i zespolonym $q$ droga macierzy nadal może mieć wartości zespolone. Warunek rzeczywistości dotyczy całej drogi. W §4 człon $q^2r(r-1)$ pochodzi z drugiej pochodnej logarytmu skali $(qt)^{-r(r-1)}$. Dzielenie przez minory jest potrzebne dopiero w układzie ilorazowym.

### IV i VI. Testy związane z RH

Zera funkcji $F$ spełniają $\Re p=-|p|+8\delta^2$, $|\Im p|=O(\sqrt{|p|})$. To konsekwencja znanego pasa i wzoru na $p$. Nie przyjęto $\delta=0$. Rząd $1/2$ i $F(0)=1$ dają iloczyn rodzaju 0. Sprzężone nierzeczywiste czynniki w rzeczywistych punktach dają dodatni iloczyn, nawet gdyby takie czynniki istniały. Na ramionach konturu (3) z IV działa sektorowy Stirling. Przy przesuwaniu pionu za ustalony próg reszta z (4) jest kontrolowana dla każdej ustalonej pochodnej. Nie jest potrzebny nieskończony szereg głównych części $1/F$. W (8) służy temu inny argument. Suma modułów szeregu $F'$ ma wzrost podwykładniczy, a odległość od $p$ na ramionach rośnie jak co najmniej stała razy $1+|s|+|p|$. Przy $t>0$ oba oszacowania wystarczają do dwóch zamian kolejności.

W IV §6 z ortogonalności do wszystkich wielomianów wynika znikanie wszystkich pochodnych w zerze funkcji holomorficznej na $\Re z>-t_0/2$. Z grupy o największej części rzeczywistej wydzielamy skończoną sumę o dodatniej średniej kwadratowej, chyba że jest zerowa. Dostajemy potrzebną gęstość. Każda para sprzężona wnosi jeden kierunek ujemny niezależnie od krotności. To tłumaczy supremum po wszystkich rzędach. Nie wolno zastąpić tego supremum testem ustalonego rozmiaru.

W VI normalizacja przez $v=\sqrt{s}/2$ usuwa czynnik 4 przy współczynnikach. W dopełnieniu Jacobiego znaki $(-1)^{rn}$ znoszą się. Dla $n\le A$ najwyższą liczebność wybieramy tylko z bloków rzeczywistych, a warunek luki wykładniczej dotyczy modułu $|a|$. W IV analogiczna luka dotyczy części rzeczywistej $p$. To różne uporządkowania. Dyskretna eliminacja w VI §3 potrzebuje wspólnego przedziału dla pierwszych $d+1$ kolumn. Odpowiedni indeks $k+n-1$ należy do tego przedziału, ponieważ stanowi ostatni wiersz rozważanego minora. Geometria sumy trygonometrycznej działa również przy rzeczywistym remisie usuniętym filtrem. Wniosek o jednej kolumnie i dolnej gęstości $1/4$ w VI §4 wymaga wskazanego tam braku dalszych punktów na okręgu. Gęstość ujemnych wartości i częstość przejść pomiędzy znakami to dwa odrębne pomiary.

### V. Jednostajność rosnących indeksów

Współrzędna $u=1-e^{z/2}$ daje $\partial_z^2=((1-u)^2\partial_u^2-(1-u)\partial_u)/4$. Przy $d=2(k-1)$ i $R<1$ mamy $d(d+1+R)\le4k(k-1)$. Czynnik pochodnych znosi nierówność sumacyjna, bo $e(1-1/k)^k\le1$ i $\sinh(t/2)\ge t/2$. W równaniu na $B$ do zbieżności potrzebne jest $v_0 C<1$, wobec czego $1-e^{-b}-v_0 Cb$ jest dodatnie dla małych $b>0$. Formalna konstrukcja daje niezerowe iloczyny zanim użyjemy ilorazów faktycznych wyznaczników. Nie ma tu indukcji zakładającej tezę.

Na obrazie dysku $R_1<1/\sqrt2$ mamy $|\Im z|\le2\arcsin R_1<\pi/2$. Zatem $\Re Q$ jest jednostajnie porównywalne z $Y$. Zmiana $q=Q+mv$ w (8) daje potęgę $5/4=9/4-1$. Na małym otoczeniu siodła $A$ pozostaje daleko od zera, więc wybór lokalnego logarytmu jest dopuszczalny. Na przesuniętym odcinku dominacja gaussowska działa w zmiennej rzeczywistej, a łączniki i pozostałe fragmenty mają stałą lukę względem $-1$. Ponieważ $P(v_*)=-1+O(m/Y)$ i $m/Y\to0$, luka wystarcza dla błędu względnego. Jednostajność na większym dysku pozwala różniczkować logarytm na mniejszym. Argument przez sprzeczność ze zbiorem $x\ge n$, $m/Y\le1/n$ poprawnie daje istnienie stałych dla małych dodatnich $m/Y$. Nie daje ich wartości. Z twierdzenia nie wynika asymptotyka ilorazów dla dowolnego ustalonego dodatniego $m/Y$.

## 3. Sprawdzone źródła i testy

- [G00 i G06, b14e321](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/README.md) określają wszystkie minory do rzędu $r$, orientację i jądro pełnej theta. Nie użyto twierdzeń o asymptotycznym tempie deficytu.
- [Statement.lean](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dfaede6d37bb019d97a223d500cbade407e0f994/W5/Statement.lean) i [AnalyticTargets.lean](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dfaede6d37bb019d97a223d500cbade407e0f994/W5/AnalyticTargets.lean) w dfaede6 potwierdzają skale $Y,x$, współczynniki Gaussa i dzielniki $i!j!$. Wynik Lean dla rzędu 5 nie jest przesłanką twierdzenia dla dowolnego rzędu.
- [Klin Schura, 54b2afb](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/54b2afb71e8406d96db9785479433765a9cb75b8/papers/clpec-right-edge-2n/Klin_Schura.md) potwierdza konwencję $D$. Z tamtego tekstu nie importujemy dodatniości klina.
- [DLMF 25.10(i)](https://dlmf.nist.gov/25.10#i) podaje pas zer i symetrię. [HKUST, rozdział 4](https://www.math.hkust.edu.hk/~machiang/5030/notes/Chap4.pdf), twierdzenia 4.7.12 oraz 4.7.16, uzasadniają użyty zakres faktoryzacji.
- [Platt i Trudgian, twierdzenie 1](https://arxiv.org/pdf/2004.09765) podaje wysokość $3\,000\,175\,332\,800$ i liczbę $12\,363\,153\,437\,138$ zer o dodatniej rzędnej. Skończone potwierdzenie położenia zer jest wejściem wyłącznie do liczbowego wniosku VI §2 w wersji bazowej. Nie odtwarzano zewnętrznych obliczeń.

Powtórzyłem [sześć poleceń](KONTROLA.md) w Pythonie 3.12.16 z SymPy 1.14.0. Wszystkie zakończyły się kodem 0. W I marginesy wyniosły $412/125$, $487/125$, $649/250$, $923/500$. W II odtworzono ograniczenia poniżej $19/20$ i $99/100$. W III sprawdzono rzędy 2–6, w IV oba modele, w V iloczyn dla rzędów 1–7, w VI cztery iloczyny skończone. Nie są to dane o położeniu nowych zer.

Dodatkowa kontrola, uruchomiona oddzielnie od tych skryptów, sprawdza rachunek I §5, tożsamości wykładników z II, dwa wyznaczniki z IIIb i IV oraz zakresy znaków z IIIb §4 na próbie $2\alpha=k+1/3$. Wynik to `H5 OK`. W ostatniej pętli sprawdzany jest znak współczynnika przy dodatnim pierwszym bloku. Kod nie rozstrzyga osobliwości tego bloku.

```python
from sympy import symbols, expand, Poly, diff, cancel, log, Rational as Q
from sympy import Matrix, factorial, prod, ff, exp
q, z, t, u, b, d = symbols("q z t u b d")
D = lambda h: q*diff(h,q)
d = 2*q-3
L = 5*log(q)/4+log(d)-q
assert cancel(-D(D(L))-q*(1+6/d**2)) == 0
assert cancel(-D(D(D(D(L))))-q*(1+6/d**2+108/d**3+324/d**4)) == 0
P=1
for n in range(1,6):
    P=expand(z*(P-diff(P,z)))
    assert min(Poly(P.subs(z,t+9),t).all_coeffs())>0
    if n<=4:
        assert min(Poly((z**n-P).subs(z,t+25),t).all_coeffs())>=0
# Algebraic checks of multiplier and remaining sectors
x,y,v,w=symbols('x y v w')
assert expand(b**2-b*(u+v)-(u-b)*(v-b)+u*v)==0
assert expand(b**2-2*b*x+(x-b)**2+y**2-((x-2*b)**2+y**2-2*b**2))==0
assert expand(x**2-y**2-2*b*b+(x-2*b)**2+y**2-2*(x-b)**2)==0
for n in range(1,6):
    for a in range(6):
        lhs=Matrix(n,n,lambda i,j: ff(z,a+i+j)).det(method='domain-ge')
        rhs=(-1)**(n*(n-1)//2)*prod(factorial(i)*ff(z,a+i) for i in range(n))
        assert expand(lhs-rhs)==0
for n in range(1,9):
    for a in range(8):
        def g(i,j):
            k=a+j-i
            return 1/factorial(k) if k>=0 else 0
        assert Matrix(n,n,g).det()==prod(factorial(i)/factorial(a+i) for i in range(n))
for k in range(10):
    for r in range(k+2,k+12):
        for m in range(2*r-2-k if (r-k)%2==0 else 2*r-4-k):
            s=m+k+Q(1,3)
            l=m+1 if m<=k else (m+k)//2+1
            n=k+2-l if m<=k else min(r-l,2)
            assert n>0 and l+n<=r
            sign=(-1)**(n*(l+m+1))*prod(ff(s,2*l+i) for i in range(n))
            assert sign<0
print("H5 OK")
```
