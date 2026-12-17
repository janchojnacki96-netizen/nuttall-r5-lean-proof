# Alfa CXCVIII · certyfikaty jedenastu dokładnych minimów

17 grudnia 2026 · C · [Twierdzenie](ALFA_CXCVII.md) · [Weryfikator](check_alfa_cxcvi.py) · [Plan](STATUS.md)

Dla każdego wiersza osobno bierzemy $x=r-3/2$, $N=r$ i $f_a(t)=e^{-Nt}(x+a e^t)\exp(-a e^t)$. Mamy $m_{f_a}(p)=0$ dla $p<r$ oraz $m_{f_a}(r)=M$. Dwie ostatnie kolumny podają całkowite wykładniki w ścisłym sprawdzeniu znaku. Przy $M>0$ mamy $-T_{r,M-1}(0)\ge 2^{b_-}$, a zawsze $T_{r,M}(0)\ge 2^{b_+}$. Przejście na całą półoś wynika z (196.2) i (197.2).

| $r$ | $a$ | $M$ | $b_-$ | $b_+$ |
|---:|---:|---:|---:|---:|
| 2 | $1/4$ | 0 | — | −7 |
| 2 | $1/8$ | 1 | −7 | −9 |
| 2 | $1/64$ | 4 | −15 | −16 |
| 2 | $1/5000$ | 10 | −29 | −30 |
| 2 | $1/5000000$ | 20 | −51 | −52 |
| 3 | $1/9$ | 1 | −13 | −14 |
| 3 | $1/300$ | 5 | −39 | −43 |
| 3 | $1/10000$ | 10 | −69 | −72 |
| 4 | $1/400$ | 5 | −70 | −76 |
| 4 | $1/15000$ | 10 | −126 | −132 |
| 5 | $1/500$ | 5 | −111 | −119 |

## 1. Całki w arytmetyce wymiernej

Niech $h(y)=(x+y)e^{-y}$. Przy precyzji $P$ wybieramy całkowite $B\ge1$ i $U$ z $2P\le a e^B\le U$. Dla $w\ge B$ mamy $h(ae^w)\le(x+2)2^{-P}$ z $y e^{-y/2}\le2$. Dla $j\ge1$, $k=j-1$ koszt ogona w $g_j(0)$ wynosi najwyżej $(x+2)2^{-P}/N^j$. Na $[0,B]$ stosujemy
$$
 g_j(0)\simeq
 \sum_{l=0}^L \frac{(-1)^l(x-l)a^l}{l!}
 \int_0^B e^{(l-N)w}\frac{w^k}{k!}\,dw.\tag{198.1}
$$
Błąd samego wielomianu dla $0\le y\le U$ jest najwyżej $(x+L+1)U^{L+1}/(L+1)!$. Wystarczy rozwinąć $x e^{-y}$ do stopnia $L$ i $y e^{-y}$ z rozwinięciem wykładniczej do $L-1$. Bierzemy $L\ge4U$ z osłoną $\le2^{-P}$, co kosztuje jeszcze $2^{-P}/N^j$ w całce. Te błędy są dodawane osobno do zaokrągleń.

Przy $d=l-N\ne0$ całka to $p_k e^{dB}+q_k$ z $p_0=1/d$, $q_0=-1/d$ oraz
$$
 p_{k+1}=(B^{k+1}/(k+1)!-p_k)/d,\qquad q_{k+1}=-q_k/d .
$$
Dla $d=0$ używamy $B^{k+1}/(k+1)!$. W kodzie aktualizujemy przedziały dla $a^l/l!$ i $e^{-NB}(ae^B)^l/l!$ w skali $2^{16P+256}$, zawsze na zewnątrz. Do odwrotności wykładniczej używamy szeregu z dodatnimi wyrazami. Po zejściu ilorazów kolejnych wyrazów od drugiego pominiętego poniżej $1/2$ i przy pierwszym pominiętym nie większym od ostatniego użytego, dwukrotność ostatniego użytego ogranicza cały ogon. Skrypt dodatkowo wymaga jej małości względem sumy. W tabeli $P=180$ dla $r\ge4$ lub $M>10$, poza tym $P=120$.

## 2. Wyznaczniki i wyszukiwanie wag

Dla $i\le m$ mamy $g_m^{(i)}(0)=(-1)^i g_{m-i}(0)$, dla $i>m$ mamy $(-1)^m f_a^{(i-m)}(0)$. Ujemne indeksy $-l$ w kodzie zawierają $(-1)^l f_a^{(l)}(0)$. Wielomiany pochodnych powstają z $P_0(s)=x+s$ przez $P_{l+1}=sP_l'-(s+N)P_l$. Wyjęcie znaków z wierszy i kolumn się skraca. Liczymy podpisany wyznacznik przez rozwinięcie po permutacjach z przedziałami wymiernymi. Kolumny tabeli to podłogi logarytmu dwójkowego **dolnej granicy** odpowiedniej dodatniej liczby, weryfikowane porównaniem ułamków. Kod sprawdza też (196.1) i (197.3) symbolicznie dla rozmiarów 1–5.

Dla dowolnego zadanego $r,M$ wystarczy przeszukiwać dodatnie wymierne $a$, równolegle zwiększając precyzję. Dla teoretycznego algorytmu można liczyć każdą skończoną sumę (198.1) przy ustalonych $P,B,L$ z dowolnie zwiększaną precyzją wewnętrzną, aż szerokość od zaokrągleń będzie $\le 2^{-P}$. Wystarcza ciągłość skończonego rachunku. Na etapie $P$ obsługujemy pierwszych $P$ liczb z ustalonej enumeracji i nie czekamy na rozstrzygnięcie znaku w przypadku przedziału zawierającego 0. Dla $M>0$ szukamy ściśle ujemnego i ściśle dodatniego wyniku na poziomach $M-1,M$, dla $M=0$ tylko dodatniego. Wnętrze przedziału z (197.2) zawiera taką liczbę, więc procedura kończy się. Tak samo przybliżamy konkretny $s_m$, szukając dwóch argumentów w żądanej odległości ze ściśle przeciwnymi znakami. Dostarczony skrypt weryfikuje zadaną listę przy ustalonych precyzjach.

**Interpretacja.** Przykład $r=2$, $M=20$ nie dotyczy funkcji theta. Pokazuje, dlaczego górnej granicy liczby całkowań dla jednego jądra nie można bez dodatkowych założeń rozciągać na wszystkie dodatnie funkcje z G06.
