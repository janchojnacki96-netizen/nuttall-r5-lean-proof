# Alfa CCXLIII · certyfikator dowolnego poziomu i dokładny warunek powodzenia

17 grudnia 2026 · [Program](certify_alfa_ccxliii.py) · [Osłony momentów](ALFA_CCXLII.md) · [Zera wymuszone](ALFA_CCXXXVIII.md) · [C4–C5](PLAN_ABC_PO_CXCVIII.md)

Dla $s=Ae^t$ z wymiernym $A>0$ i $f=e^{-s}P(s)>0$ z wymiernym wielomianem Laurenta badamy dowolne $p,m$. Certyfikator działa na całej półosi. Poniżej podajemy warunek konieczny i wystarczający na istnienie dodatniego certyfikatu tej metody oraz rodzinę z dokładnym minimum 2. Ogólne zerowanie po usunięciu wspólnego czynnika pozostaje oddzielnym problemem.

## 1. Wielomiany na sympleksie

Piszemy $R_j=R_{j,0}$, $g_m=I^mf$, $D=s\partial_s$. Budujemy wielomian z (238.1)
$$
 U(s,R)=s^b e^{ps} T_p(g_m)=C(s)V(s,R),\qquad C\text{ moniczny}.
$$
Tu $C$ jest największym wspólnym dzielnikiem wszystkich współczynników po zmiennych $R_1,\ldots,R_m$. W programie $b$ jest iloczynem $p$ i najmniejszego nieujemnego przesunięcia dopuszczonego przez zadeklarowaną dolną granicę wykładników. Całkowanie potęgi ujemnej nie zwiększa tego kosztu, podobnie różniczkowanie po czasie.

Dla $n\ge m\ge1$ połóżmy $W=sD_n$, $B_j=W r_{j,n}$ z [CCXLII](ALFA_CCXLII.md). Wówczas $E_n=n/W$. Wprowadzamy $u_0,\ldots,u_m$ dodatnie, $S=\sum_{i=0}^m u_i$. Przy $d=\deg_R U$ tworzymy jednorodny wielomian
$$
 \mathcal U_n=(WS)^d U\left(s,\left(\frac{B_j S+n u_j}{W S}\right)_{j=1}^m\right)
 =\sum_{|\alpha|=d} A_{\alpha,n}(s)u^\alpha. \tag{243.1}
$$
Na przekroju $S=1$ prawdziwe momenty są punktem wewnętrznym z (242.3). Podstawienie jest odwracalne na tym przekroju dla każdego $s>0$. Zatem wszystkie $A_{\alpha,n}(s)$ znikają jednocześnie wtedy i tylko wtedy, gdy $C(s)=0$. Istotnie wielomian zerowy na otwartym zbiorze jest tożsamościowo zerowy.

**Reguła sukcesu.** Sprawdzamy $A_{\alpha,n}\ge0$ na $[A,\infty)$ dla wszystkich indeksów. Dla $p<r$ wymagamy dodatkowo, by $C$ nie miał pierwiastka w $(A,\infty)$. Dla $p=r$ dopuszczamy dokładne zero. Gdy $d=0$, wystarcza bezpośrednio test wielomianu z [CCXLI §2](ALFA_CCXLI.md). Znak sprawdzamy przez współczynniki po przesunięciu lub rozkład bezkwadratowy i liczbę pierwiastków na otwartej półosi.

**Reguła odmowy.** Wystarcza wewnętrzne zero $C$ dla niższego rozmiaru albo wymierny punkt $s\ge A$, w którym wszystkie współczynniki są niedodatnie, a któryś ściśle ujemny. W tym drugim przypadku rzeczywisty wyznacznik jest ściśle ujemny również na pewnym przedziale. Wystarczy zwiększać dokładność $n$ i zagęszczać listę świadków, jeśli występuje ściśle ujemna wartość. Dla porażki wyłącznie przez niewymuszone zero niższego rozmiaru zawsze można osobno szukać ujemnego minora wartości z [CXCIX](ALFA_CXCIX.md).

## 2. Kiedy na pewno wystarczy skończone $n$

Dla jednego testu z $d>0$ dodatni certyfikat istnieje wtedy i tylko wtedy, gdy
$$
 C(s)\ge0\ (s\ge A),\qquad C(s)>0\ (s>A\text{ przy }p<r),\qquad
 V(s,R(s))>0\ (s\ge A). \tag{243.2}
$$
Wystarczy wtedy każde dostatecznie duże $n$.

**Konieczność.** Przy $s$ poza zerami $C$ przynajmniej jeden współczynnik z (243.1) jest dodatni. Po podzieleniu wszystkich przez $C$ otrzymujemy współczynniki dla $V$. W każdym punkcie, także w zerze $C$, przynajmniej jeden z podzielonych współczynników jest niezerowy. Zmiana znaku $C$ we wnętrzu jest niemożliwa, bo wymuszałaby przez ciągłość jednoczesne zerowanie wszystkich podzielonych współczynników. Moniczność daje więc nieujemność $C$ na domkniętej półosi. Wobec tego współczynniki po podziale są nieujemne przez ciągłość, a prawdziwy punkt ma wszystkie $u_i>0$. To daje ścisłość reszty nawet w zerze $C$.

**Wystarczalność.** Podzielmy współczynnik dla $V$ o indeksie $\alpha$ przez $W^d\binom{d}{\alpha}$. Po zastąpieniu wszystkich wierzchołków sympleksu przez prawdziwy wektor momentów wynik byłby dokładnie $V(s,R(s))$ przez rozwinięcie $S^d$. Każda współrzędna wierzchołka różni się od odpowiedniego momentu o najwyżej $E_n$. Współrzędne są ograniczone przez $1/A$ dzięki (242.1)–(242.2). Po rozwinięciu każdego jednomianu i teleskopowym odjęciu iloczynów różnica jest ograniczona przez $K(1+s)^{b_0}E_n$ z pewnym stałym wykładnikiem wielomianowym. Dokładniej, można użyć
$$
 d\,\max(1,A^{-1})^{d-1} E_n(s)\sum_{\gamma}|[R^\gamma]V(s,R)|.
$$
Dodatnia funkcja w (243.2) ma na ogonie asymptotykę $c s^\mu$ z $c>0$ przez [CC §2](ALFA_CC.md), po wyjęciu wykładniczej i podzieleniu przez moniczny $C$. Na każdym zwartym podprzedziale $[A,\infty)$ ma dodatnie minimum. Zbieżność z CCXLII §3 daje więc ścisłą dodatniość wszystkich podzielonych współczynników równocześnie na całej półosi. Mnożymy z powrotem przez $C$. Dla odmowy w punkcie ujemnym ten sam argument stosujemy do $U$ bez dzielenia przez $C$.

W konsekwencji dla każdego $r$ i każdej funkcji, dla której (243.2) zachodzi na pierwszym poprawnym poziomie we wszystkich rozmiarach z $d>0$, istnieje kończące się szukanie minimum. Równolegle szukamy sukcesu i odmowy na poprzednim poziomie, włączając próbę z minorami wartości. Przy minimum 0 wystarczy sukces. Poniższa implementacja ma jawne limity i nie wykonuje dodatkowego szukania minorów wartości. Gdy któryś test nie przejdzie w zadanym budżecie, program zwraca jedynie potwierdzone granice. Ograniczony budżet nigdy nie stanowi dowodu zera.

## 3. Rodzina z dwoma całkowaniami i dowolnie wysokim stopniem

Niech $h\ge4$ będzie całkowite, $D_0=(h-1)!$, $H_j=\sum_{i=1}^j 1/i$, $H_0=0$ i $H=H_{h-1}$. Wtedy
$$
 \boxed{P(s)=c+s^h,\quad 1\le c\le D_0/H,\quad 0<A\le1/2
 \quad\Longrightarrow\quad m_f(2)=2.} \tag{243.3}
$$
Tu $A,c$ mogą być rzeczywiste. Ścisły sukces drugiego poziomu zachodzi na całym $s>0$.

Po wyjęciu $e^{-s}$ pierwsze dwie całki to $Q+cR_1$ oraz $U_0+cR_2$, gdzie
$$
 Q=D_0\sum_{i=0}^{h-1}s^i/i!,\qquad
 U_0=D_0\sum_{i=0}^{h-2}(H-H_i)s^i/i!.
$$
Wielomian $Q^2-(s^h+c)U_0$ ma nieujemne współczynniki. Dla stopnia $i<h$ wystarczy $D_0^2 2^i/i!\ge cD_0H/i!$. Dla stopnia $h+l$, $0\le l\le h-2$, po podzieleniu przez $D_0/l!$ wystarczy
$$
 \sum_{i=l+1}^{h-1}\frac{(h-1)!\,l!}{i!(h+l-i)!}\ge\sum_{i=l+1}^{h-1}\frac1i .
$$
Każdy składnik spełnia nierówność osobno przez porównanie $i-l-1$ kolejnych czynników w $(h-1)!/(h+l-i)!$ z czynnikami w $(i-1)!/l!$.

Ponadto $R_2<R_1^2$, bo $R_2=\int_0^\infty e^{-w}R_1(s+w)\,dw/(s+w)$ i $R_1$ ściśle maleje. Mamy $sR_1<1$ i $Q\ge s^{h-1}$. Wobec tego
$$
 e^{2s}T_2(g_2)
 =Q^2-(s^h+c)U_0+c(2QR_1-s^hR_2)+c^2(R_1^2-R_2)>0 .
$$
Z drugiej strony w $s=1/2$ pierwszy poziom ma znak
$$
 (c+2^{-h})^2-\tfrac12\big(c-(2h-1)2^{-h}\big)(Q+cR_1).
$$
Dla $h\ge5$ wyraz dodatni jest $\le(33/32)^2 c^2$. Odejmujemy co najmniej $(23/32)(3/4)cD_0$ przez $Q\ge3D_0/2$. Wystarczy $D_0\ge2c$ oraz $(33/32)^2<2(23/32)(3/4)$. Dla $h=4$ mamy $Q(1/2)=79/8$, $1\le c\le36/11$. Wypukła funkcja $(c+1/16)^2-(79/16)(c-7/16)$ jest ujemna na obu końcach, więc także pomiędzy nimi. Zatem pierwszy poziom zawodzi, również gdy $A=1/2$ przez ciągłość. Dziedziczenie wyklucza poziom zerowy. Dowód (243.3) jest niezależny od testów liczbowych.

## 4. Uruchomienie i wyniki

W jednym katalogu umieszczamy [certify_alfa_ccxliii.py](certify_alfa_ccxliii.py) i [certify_alfa_ccxli.py](certify_alfa_ccxli.py). Wystarcza Python 3 z SymPy.

```bash
python3 certify_alfa_ccxliii.py
python3 certify_alfa_ccxliii.py --A 1/2 --rank 5 --coeff 1 0 0 0 1 --max-m 3 --max-n 4
```

Współczynniki podajemy od najniższej potęgi, domyślnie od zera. Pierwsze wywołanie sprawdza poniższe dokładne minima dla $A=1/2$ oraz przykłady z potęgami ujemnymi i niepełnym wynikiem.

| $P$ | $r$ | Minimum | Najwyższe użyte $n$ na poziomie sukcesu |
|---|---|---:|---:|
| $1+s^4$ | 2, 3, 4 | 2 | 2 |
| $1+s^4$ | 5 | 3 | 4 |
| $1+s^{10}$ | 3, 4 | 3 | 4 |
| $1+s^{10}$ | 5 | 4 | 4 |

Na przykład przy $P=1+s^4$ i $r=5$ porażkę poziomu 2 wymusza rozmiar 5 w $s=1/2$. Dla poziomu 3 badamy kolejno 10, 20, 20 i 20 współczynników z (243.1). Testy obejmują także oba rzeczywiste styki (238.3). W tej samej implementacji dla $P=50000+s^6$, $A=1/2$, $r=2$, z limitem $m=2$, $n=8$ i głębokością świadków 2 dostajemy tylko $1\le m_f(2)\le2$. Przy tym samym limicie $n=8$ zwiększenie głębokości do 6 daje ścisłą odmowę poziomu 1 w $s=29/6$ i dokładne minimum 2.
