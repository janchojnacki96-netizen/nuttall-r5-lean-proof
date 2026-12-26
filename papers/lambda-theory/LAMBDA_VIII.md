# Lambda VIII. Próba F9 bez zakładania RH

26 grudnia 2026 · Λ.F9, H6 · wynik częściowy

Stosujemy [IV](LAMBDA_IV.md) i sprawdzamy trzy drogi do wykluczenia biegunów. W każdej wskazujemy dokładnie, gdzie kończy się argument. Nie używamy rozkładu wszystkich zer na prostej. Poniżej $H(t)=\sum_p m_p e^{pt}$ z IV, a $T=3\cdot10^{12}$ jest wysokością zweryfikowaną przez [Platta i Trudgiana](https://arxiv.org/pdf/2004.09765).

## 1. Obszar właściwego znaku pochodnej logarytmicznej

Niech $p=u+iv$ przebiega zera $F$, $s=x+iy$, $y>0$. Dla nierzeczywistej pary $p,\bar p$ jej wkład do $-\Im R(s)/y$, bez wspólnej krotności, wynosi

$$
\frac{2((x-u)^2+y^2-v^2)}
{((x-u)^2+(y-v)^2)((x-u)^2+(y+v)^2)}.
$$

Każdy rzeczywisty punkt daje wkład dodatni. Z IV §1 mamy $v^2\le4(1-u)$, a dla $v\ne0$ również $u<U=1-4T^2$. Maksymalizując $4(1-u)-(x-u)^2$ przy $u\le U$ otrzymujemy

$$
y^2\ge
\begin{cases}
8-4x & x\le U+2,\\
4(1-U)-(x-U)^2 & x>U+2
\end{cases}
\quad\Longrightarrow\quad \Im R(x+iy)<0
$$

tam, gdzie $F$ nie znika. Istnieją rzeczywiste punkty $p$, więc nierówność jest ostra. Zamiana sum jest uzasadniona IV (1). Każda przeszkoda musi leżeć w pozostałym obszarze w pobliżu ujemnej półosi. W szczególności nie wystarcza dowód dla dowolnie dużych $|s|$ przy kącie oddzielonym od tej półosi.

## 2. Nierówność IV (10) dla wszystkich wielomianów do jawnego stopnia

**Twierdzenie 1.** Przy $t\ge10^{-11}$ i dla każdego niezerowego rzeczywistego wielomianu $Q$ stopnia poniżej $N=300\,000\,000\,000$ zachodzi

$$
\mathcal B_t(Q)=\sum_p m_p e^{pt}Q(p)^2>0.
\tag{1}
$$

To dokładnie lewa strona IV (10) z $2$ zastąpionym przez $t$ według IV (8). W szczególności obejmuje $t=2$. Nie wymaga arytmetycznego wyliczenia tak dużej macierzy.

**Dowód.** Dla $j=0,\ldots,N-1$ bierzemy po jednym zerze z wysokością w przedziale $(b_j,b_j+8]$, $b_j=10^{11}+9j$. Przedziały mieszczą się poniżej $2.8\cdot10^{12}$. W każdym jest zero, ponieważ dla $G$ z VII §3 mamy $8G'(10^{11})>28$, a błąd zliczania z [Hasanalizade–Shen–Wong](https://arxiv.org/pdf/2107.06506) (z [korektą stałej do 9.4925, Bellotti–Wong, s. 2, przypis 1](https://arxiv.org/pdf/2412.15470#page=2)) jest mniejszy niż 14 na obu końcach. Dostajemy rzeczywiste punkty $p_j=-4\gamma_j^2$ z $|p_j-p_l|>8\cdot10^{11}$ dla $j\ne l$. Można więc unormować $\max_j |Q(p_j)|=1$. Wkład rzeczywisty jest co najmniej $\exp(-4(2.8\cdot10^{12})^2t)$.

Nierzeczywiste punkty pochodzą z $\gamma>T$. Ponieważ $|p|\le4\gamma^2+1$, ze wzoru Lagrange’a i oszacowania każdego czynnika w iloczynie przez $10\gamma^2/(8\cdot10^{11})$ wynika

$$
|Q(p)|\le N\,[10^{15}(\gamma/T)^2]^{N-1}.
$$

W przedziale $kT\le\gamma<(k+1)T$, $k\ge1$, używamy co najwyżej $((k+1)T)^2$ zer liczonych z krotnościami. Mamy
$4(kT)^2-1-4(2.8\cdot10^{12})^2>4\cdot10^{24}k^2$.
Po podzieleniu przez dolne oszacowanie wkładu rzeczywistego logarytm majoranty modułu tej grupy wynosi co najwyżej

$$
2\log((k+1)T)+2\log N+
2(N-1)(35+2\log(k+1))-4\cdot10^{13}k^2
\le -10^{13} k^2.
$$

Istotnie $\log(k+1)\le k$, $\log T<30$, $\log N<27$ i $\log(10^{15})<35$. Suma tak oszacowanych modułów względnych jest mniejsza niż $1/2$. Wkład od rzeczywistych zer przewyższa możliwą stratę. To kończy dowód. Stałe sprawdza [test wymierny](check_lambda_VII.py).

**Dlaczego nie wystarczy zwiększać $t$.** Załóżmy istnienie nierzeczywistego punktu $p_0$ o największej części rzeczywistej $u$ wśród nierzeczywistych. Wybierzmy skończony zbiór $S$ wszystkich różnych punktów z $\Re p\ge u$. Dla każdego $t$ istnieje rzeczywisty wielomian $Q_t$ stopnia poniżej $|S|$, zerowy w $S$ poza tą parą, o wartościach

$$
Q_t(p_0)=i e^{-it\Im p_0/2},\qquad Q_t(\bar p_0)=\overline{Q_t(p_0)}.
$$

Jest to zwykła interpolacja na stałych węzłach. Współczynniki są wspólnie ograniczone. W (1) wybrana para daje $-2m_{p_0} e^{ut}$. Pozostały ogon to $o(e^{ut})$ przez zdominowanie dla $t\ge1$ szeregiem $C\sum m_p e^{\Re p-u}(1+|p|)^{2|S|}$ w zakresie $\Re p<u$. Stąd przy fałszywej RH dla każdego dostatecznie dużego $t$ wystarczyłby jeden ustalony wymiar do wykrycia naruszenia.

W konsekwencji już istnienie ciągów $r_l,t_l\to\infty$ z dodatnią półokreślonością macierzy $[H^{(i+j)}(t_l)]_{i,j<r_l}$ jest równoważne RH. Wystarczy nawet $r_l\to\infty$ i $\inf_l t_l>0$. Albo pewien podciąg czasów dąży do nieskończoności i stosujemy interpolację powyżej, albo istnieje podciąg z granicą $t_*>0$. Przez ciągłość każdego ustalonego bloku dostajemy wówczas IV (9) z indeksem zero. W (1) potrafimy obecnie zwiększać $t$, utrzymując ograniczony rząd.

## 3. Odwrócenie nieskończoności i dokładny pomiar wzrostu

Dla $b>0$ połóżmy

$$
I(b)=\limsup_{x\to\infty}\frac1x\log|H(x(1+ib))|.
$$

Przy zerze funkcji dopuszczamy wartość $-\infty$ pod granicą górną. Zachodzi

$$
I(b)=\max_p(\Re p-b\Im p),\qquad
\boxed{\lim_{v\downarrow0}v I(1/v)=\sup_p|\Im p|}.
\tag{2}
$$

Wartość po prawej może być nieskończona. Dla ustalonego $b$ wykładniki rzeczywiste dążą do $-\infty$ jak $-4\gamma^2+O_b(\gamma+1)$, więc maksimum jest osiągane na zbiorze skończonym. Po jego wyjęciu zostaje suma wykładników o różnych częstościach i reszta $o(1)$ przez bezwzględną zbieżność dla $x\ge1$. Średni kwadrat modułu tej sumy dąży do sumy kwadratów krotności. To daje równość dla granicy górnej również przy remisie. Przez sprzężenie $vI(1/v)=\max_p(v\Re p+|\Im p|)$. Ponieważ $\Re p<0$ (z IV i skończonej weryfikacji), wyrażenie rośnie przy $v\downarrow0$ i każdy ustalony punkt daje dolną granicę w granicy. Stąd (2).

**Próba domknięcia.** Przez IV (8) funkcję $H$ znamy z jądra dualnego na osi i przez kontynuację w prawej półpłaszczyźnie. Z samego pasa krytycznego dostajemy $I(b)\le 1+b^2$ przez maksymalizację $1-4\gamma^2+4b\gamma$. Dla $0<b\le T/2$ wszystkie nierzeczywiste składniki mają wykładnik co najwyżej $1-2\gamma^2<0$, rzeczywiste też mają ujemny. Daje to $I(b)<0$ na tym zakresie. Po odwróceniu skali $v=1/b$ brakuje kontroli przy $0<v<2/T$.

Wystarczyłoby uzyskać dla ciągu $v_l\downarrow0$ górną granicę $v_l I(1/v_l)\le o(1)$ bez użycia położenia wszystkich zer. Oszacowanie pasowe daje tylko $v+1/v$. Nawet jedna para z $\Im p\ne0$ wnosiłaby dolną granicę $|\Im p|+v\Re p$, dodatnią na dostatecznie małych skalach. Takiego wkładu nie usuwają inne pary, co zapewnia dowód (2). Brakująca ocena wzrostu jest oddzielnym problemem. Nie wynika z twierdzenia V, gdzie obracamy argument innego jądra.

## 4. Ile ujemnych wyznaczników wymusiłaby jedna czwórka?

W warunkach VI §4 przy rzeczywistych danych o pasie zer można wzmocnić $1/4$. Dla nierzeczywistej litery $a$ mamy $0<|\theta|=2\arctan(|\beta-1/2|/\gamma)<1/T$. Jeśli $\theta/(2\pi)=h/q$ jest wymierne w postaci skróconej, to $q>2\pi T$. Z oszacowania na wierzchołki wielokąta w VI wynika, że dolna gęstość każdego z dwóch ścisłych znaków jest co najmniej $1/2-1/q>1/2-1/(2\pi T)$. Przy kącie niewymiernym obie gęstości wynoszą $1/2$. Jest to wniosek warunkowy o częstości znaków w jednej kolumnie, różny od częstości zmian między sąsiadami.

**Stan F9.** Próba została przeprowadzona. Nierozstrzygnięte pozostają globalny znak z IV, kontrola nieograniczonego rzędu w (1) oraz granica zero w (2). Każdy z tych celów wystarczyłby samodzielnie do dowodu RH.

## 5. Zmiany między sąsiednimi rzędami przy jednej pierwszej parze

Możemy również zmierzyć dokładnie wielkość z VI, twierdzenie 1, punkt 2, w przypadku jednej pary z VI §4. Połóżmy $n=A+1$, $\omega=|\arg a|$ i niech $E_n(R)$ liczy indeksy $1\le r\le R$ z $D(n,r)D(n,r+1)\le0$. Niech $Z_n(R)$ liczy dokładne zera $D(n,r)$ w tym samym zakresie. Wtedy

$$
E_n(R)-Z_n(R)=\frac{\omega}{\pi}R+O(1).
\tag{3}
$$

Po podzieleniu przez dodatni czynnik z VI §4 mamy $\cos(\omega r+\phi)+o(1)$ z pewnym $\phi$ i $0<\omega<1/T$. Wokół każdego rzeczywistego miejsca zerowego tego kosinusa w zmiennej $r$ zaznaczamy przedział promienia $1/3$. Odległość kolejnych środków to $\pi/\omega>3$. Każdy przedział zawiera najwyżej jeden indeks całkowity. Poza nimi moduł kosinusa jest co najmniej $\sin(\omega/3)>0$, więc od pewnego miejsca znak jest ściśle ustalony. Przy przejściu przez przedział bez indeksu mamy jedno przejście między różnymi znakami. Gdy w środku przedziału jest indeks, jego dwaj sąsiedzi mają przeciwne znaki. Jeśli wyraz na wyróżnionym indeksie jest niezerowy, spośród dwóch przejść dokładnie jedno wchodzi do $E_n$. Jeżeli znika, oba wchodzą do $E_n$, a jedno odliczamy przez $Z_n$. Grupy przejść są rozłączne. Krańce i stały odcinek początkowy zmieniają rachunek o $O(1)$. Zliczenie środków daje (3). Można wziąć przedziały domknięte, ponieważ oszacowanie na ich końcach nadal obowiązuje.

Przy niewymiernym $\omega/(2\pi)$ mamy $Z_n(R)=o(R)$ przez równomierny rozkład faz z VI §4, stosowany do dowolnie małych otoczeń miejsc zerowych kosinusa. Przy kącie wymiernym o mianowniku $q$ dokładne zera na ogonie mogą leżeć tylko w co najwyżej dwóch klasach reszt modulo $q$. Zatem dolna gęstość zdarzeń z VI jest zawsze co najmniej $\omega/\pi>0$ w tym przypadku jednej pary. Wielkość ta zależy od nieznanego odchylenia zera od prostej. Nie ma tu stałej dolnej niezależnej od tego odchylenia ani wniosku o dowolnych remisach.

**Kilka par bez dominującego punktu rzeczywistego.** Ten sam indeks $A+1$ wykrywa również wiele par na pierwszym okręgu, jeżeli maksymalna krotność punktu nierzeczywistego jest większa od krotności punktu rzeczywistego na nim (brak punktu oznacza zero). W rozwinięciu VI §2 po zajęciu wcześniejszych bloków pozostaje jedno miejsce. Wybieramy je z każdego bloku o największej krotności. Po podzieleniu przez dodatnią skalę z VI §4 z tą krotnością dostajemy sumę $S_k+o(1)$ typu VI §3. Współczynniki są niezerowe z konfluentnego wyznacznika Vandermonde’a i VI (2), a częstotliwości różne i niezerowe. Oszacowania dwóch średnich z VI §3 dają oba ścisłe znaki w każdym dostatecznie odległym bloku pewnej stałej długości. Przy równie silnym bloku rzeczywistym w tej sumie może wystąpić wyraz stały. Wtedy pozostaje argument wielokolumnowy z VI.
