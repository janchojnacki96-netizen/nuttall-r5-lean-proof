# Λ.H5. Osobna kontrola Lambda VII

**Werdykt.** Po przyjęciu jawnych dziedzin $n\ge1$, $0<y<\min X$ w lemacie 1 oraz $1<u<\min_i x_i/y_j$ w (3) argument z [VII](LAMBDA_VII.md) daje pełne kolumny $1\le n\le11\,464\,000\,000\,000$, $r\ge1$. Warunki te są spełnione w rachunku liczbowym. Kolumna zerowa jest trójkątna. Wynik opiera się na dwóch skończonych lub jawnych twierdzeniach o zerach opisanych w §3. W oszacowaniu nie przyjmuje się RH dla nieweryfikowanego ogona. Nadal pozostają większe kolumny.

Raport dotyczy dowodu przez Pieriego i warunkowanie na kształtach par z 26 grudnia 2026. Jest kontrolą wewnętrzną. Zależności zewnętrzne sprawdzono na poziomie treści twierdzeń. Nie odtwarzano weryfikacji zer ani dowodów klasycznych reguł funkcji Schura.

## 1. Mnożnik wykładniczy w lemacie 1

Uzupełnijmy $\mu$ zerami do dokładnie $n$ części, biorąc $R=0$ dla pustej partycji. W zapisie $x^{-T}$ wykładnik przy $x_i^{-1}$ jest krotnością $i$ w tablicy $T$. Po obrocie dopełnienia w prostokącie $R^n$ warunek poziomego paska pozostaje warunkiem poziomego paska, a górna granica pierwszej części jest konieczna. Dla $a_k=[y^k]s_\mu(X,y)$ i $\eta$ z VII dostajemy tożsamość rozkładu łącznego

$$
\Pr_q\left(\sum_i G_i=k,\ E\right)=
\frac{\prod_i(1-q_i)}{s_\eta(X^{-1})(\prod_i x_i)^R}
\,a_k y^k,\qquad q_i=y/x_i .
$$

Istotnie para z tablicy i słowa o licznościach $g_i$ ma wagę proporcjonalną do $x^{-T}\prod_i x_i^{-g_i}y^{\sum g_i}$. Reguła wstawiania wierszowego dla słowa niemalejącego jest bijekcją na tablice, których kształt powstaje przez dodanie poziomego paska. Przy znanej $\eta$ i tablicy wynikowej wszystkie pola paska są ustalone, więc odwrócenie nie wymaga dodatkowego mnożnika liczby dróg. Ograniczenie $\zeta_1\le R$ odtwarza dokładnie $a_k$ po dopełnieniu. To dowodzi, że prawo $M$ jest prawem sumy geometrycznych po nałożeniu $E$.

Przy ustalonej tablicy początkowej jej pierwszy wiersz ewoluuje bez wpływu wierszy niższych. Jest to stan algorytmu długości najdłuższego niemalejącego podciągu po przeczytaniu starego pierwszego wiersza i słowa. Zwiększenie jednej liczności $g_i$ w uporządkowanym słowie zachowuje stare słowo jako podciąg. Zatem $E$ jest malejące współrzędnie. Podniesienie parametrów z $q_i$ do $u q_i$ nie zmienia rozkładu początkowej tablicy. Możemy zachować tę samą tablicę i użyć tych samych niezależnych kwantyli dla obu wektorów liczności. Stąd

$$
\mathbb E(u^M)=\prod_i \frac{1-q_i}{1-uq_i}
\frac{\Pr_{u q}(E)}{\Pr_q(E)}
\le\prod_i\frac{1-q_i}{1-uq_i}.
$$

Zdarzenie pustego słowa zapewnia dodatni mianownik. Dla dodatkowych liter $Z$ rozgałęzienie daje dodatnią mieszaninę, a granica nie zależy od $\mu$. W szczególności wolno zaliczyć do $Z$ drugi egzemplarz litery $y$. Litery o równych wartościach zachowują odrębne etykiety aż do podstawienia w wielomianie.

## 2. Kontrola praw warunkowych

Niech $W=X\cup Z$ będzie alfabetem stałych liter dodatnich. Ustalmy kształty $\nu_h$ wszystkich par $h\ne j$ o dodatniej masie w $P_*$. Po zsumowaniu kształtów w $W$ wielomian opisujący pozostałą parę, **przed** nałożeniem $|C_j|$, ma postać

$$
R_j(v,w)=\sum_{\mu\subseteq\lambda}
c^\lambda_{\mu,(\nu_h)_{h\ne j}}
s_\mu(W,v,w).
$$

Współczynniki są nieujemnymi liczbami Littlewooda–Richardsona dla wielu czynników. Otrzymujemy je z łączności mnożenia i rozgałęzienia. Wagi ustalonych par na modułach oraz ich $|C_h|$ są wspólnym dodatnim czynnikiem. Nie jest potrzebne warunkowanie na ścieżce rozgałęzienia ani na kształcie liter stałych. Takie dodatkowe warunkowanie wymagałoby nowego argumentu.

Dla tej mieszaniny wartość oczekiwana $u^M$ to $R_j(uy_j,y_j)/R_j(y_j,y_j)$. Ograniczenie z lematu 1 nadal działa, bo $\ell(\mu)\le n$. Po rozwinięciu w dwuliterowej bazie Schura przy kształcie $(b+d,b)$ jest dokładnie $d+1$ jednomianów o równych wagach. Stąd $\mathbb E(u^M\mid b,d)\ge u^d/(d+1)$. Stosunek kolejnych dolnych ograniczeń wynosi $u(d+1)/(d+2)$. Przy $u\ge1+1/(\lceil L\rceil+1)$ jest co najmniej 1 na interesującym ogonie. To daje (3) dla każdego ustalenia pozostałych kształtów w nośniku.

Jeżeli $Q$ oznacza właśnie to prawo warunkowe przed ostatnim mnożeniem, wówczas

$$
P_*(C_j<0\mid \nu_{h\ne j})
=\frac{\mathbb E_Q[|C_j|\mathbf1_{\{C_j<0\}}]}
{\mathbb E_Q|C_j|}
\le\frac{\epsilon_j}{c(1-\epsilon_j)}.
$$

Zera $C_j$ dają masę zero po zmianie wag. Sumując po pozostałych kształtach i używając oszacowania sumy prawdopodobieństw, ograniczamy prawdopodobieństwo nieparzystej liczby ujemnych czynników. To jest dokładnie strata w $s_\lambda(z)/B$. Dodatnie ograniczenie $B\ge s_\lambda(X)$ bierze się z jednego wyboru pustych kształtów par. Przy przejściu do granicy trzymamy ten sam $X$ i dodajemy kompletne pary. Dla każdej ustalonej partycji zbieżność bezwzględna wynika z $\sum|z_\rho|<\infty$.

## 3. Zależności liczbowe i normalizacja

[Platt i Trudgian, twierdzenie 1](https://arxiv.org/pdf/2004.09765) dają weryfikację powyżej $H=3\cdot10^{12}$. [Hasanalizade, Shen i Wong, wniosek 1.2, wzór (1.5)](https://arxiv.org/pdf/2107.06506) (z [korektą stałej do 9.4925, Bellotti–Wong, s. 2, przypis 1](https://arxiv.org/pdf/2412.15470#page=2)) dają podane w VII współczynniki błędu dla $T\ge e$ i liczenie przy $0<\gamma\le T$. Stosujemy ten wynik tylko od 3 wzwyż. Sprawdzenie definicji [VI §1](LAMBDA_VI.md) daje $a=-1/(4(\rho-1/2)^2)$, więc liczba komórek $nr$ prostokąta odpowiada czynnikowi $4^{nr}$, a ograniczenie długości dotyczy $n$.

Przy $U=0.93H$ rachunek daje w przybliżeniu $G(U)-14=11\,464\,810\,351\,547.78$ i $G'(U)=4.268406$ po zaokrągleniu. Po korekcie stałej funkcja błędu w (1.5) jest rosnąca i przy $H$ daje mniej niż $13.339$. W całkowaniu przez części granica błędu na $(3,U]$ to $28w(U)$, a pozostałe $12w(U)$ wystarcza do pokrycia zer do 3. W ten sposób prawa strona (5) podzielona przez $H$ jest mniejsza niż $3.110226$. Logarytmiczna strata po podstawieniu słabszego $3.111$ przy $h=10^{-4}$ pozostawia

$$
3.13(h-h^2/2)-\frac{3.111 h}{1-h w(U)}>1.685\cdot10^{-6}.
$$

Dla każdej pary $T\ge H$ można więc wziąć wspólną mniejszą stopę $1.6\cdot10^{-6}$. Oszacowanie $\log(4T)/T$ wymaga tylko sprawdzenia lewego końca, bo ta funkcja maleje dla $T\ge H$. Również $\sin(3.131)/3.131>1/400$. Dla każdego przedziału w sumie po $k$ zmienna $T$ dominuje rzędną $\gamma$. Zatem zgadza się kierunek nierówności używającej $N((k+1)H)$. Wartości dziesiętne tutaj służą kontroli wielkości. Ścisłe wystarczające nierówności z rozdziału odtworzył [skrypt wymierny](check_lambda_VII.py), w tym 498 prób mnożnika (2).

## 4. Niezależny test kształtów po warunkowaniu

Poniższy kod wykorzystuje wyłącznie bibliotekę standardową Pythona. Zamiast obliczać liczby Littlewooda–Richardsona wprost, oblicza $s_{\lambda/\nu}(X,v,w)$ przez usuwanie pasków poziomych. Jest to dokładnie $R_j$ z §2 przy jednej drugiej parze o ustalonym kształcie $\nu$. Z kolejnych różnic współczynników jednomianów otrzymujemy współczynniki w dwuliterowej bazie Schura. Odtwarzamy sumę mas, ograniczenie (2) i (3) po warunkowaniu dla $u=3/2$, $y=1$ oraz rozmiaru $\lambda$ do 9. Uruchomienie w Pythonie 3.12.16 z włączonymi asercjami dało **941** przypadków bez odchylenia. Test jest skończoną kontrolą dowodu.

```python
from collections import defaultdict
from functools import lru_cache
from fractions import Fraction as F
from itertools import product

def partitions(k,n,t):
    if not n:
        if k==0: yield ()
        return
    for a in range(min(k,t),-1,-1):
        for v in partitions(k-a,n-1,a): yield (a,)+v

@lru_cache(None)
def terms(lam,nu,X,j=2):
    if not j and not X: return {(0,0):1} if lam==nu else {}
    a=1 if j else X[-1]
    out=defaultdict(int)
    # Remove all occurrences of the largest remaining letter.
    for mu in product(*(range(max(b,c),d+1)
               for b,c,d in zip(lam[1:]+(0,),nu,lam))):
        k=sum(lam)-sum(mu)
        for (i,h),w in terms(mu,nu,X if j else X[:-1],max(j-1,0)).items():
            out[i+k*(j==1),h+k*(j==2)] += w*a**k
    return dict(out)

if not __debug__: raise RuntimeError("Run without -O")
cnt=0
for X in [(3,), (3,3), (3,4,5)]:
    n=len(X)
    u=F(3,2)
    B=F(1)
    for x in X: B *= (x-1)/(x-u)
    for k in range(10):
        for lam in partitions(k,n,k):
            for d0 in range(lam[0]+1):
                for b0 in range(min(d0,lam[1] if n>1 else 0)+1):
                    nu=(d0,) if n==1 else (d0,b0)+(0,)*(n-2)
                    T=terms(lam,nu,X)
                    assert T and all(T.get((h,i))==z for (i,h),z in T.items())
                    # y=1, other pair fixed to shape nu
                    A=sum(T.values())
                    assert sum(w*u**i for (i,h),w in T.items()) <= A*B
                    C={(i-h,h):z-T.get((i+1,h-1),0)
                       for (i,h),z in T.items() if i>=h}
                    assert min(C.values())>=0
                    assert sum((d+1)*w for (d,b),w in C.items())==A
                    for l in range(1,k+1):
                        assert sum((d+1)*w for (d,b),w in C.items() if d>=l) <= A*(l+1)*B/u**l
                    cnt+=1
print(cnt)
```
