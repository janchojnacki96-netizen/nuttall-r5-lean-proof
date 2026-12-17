# Alfa CCXXVII · różne granice na tej samej siatce wag

17 grudnia 2026 · [A6 i A8](ARCHIWUM_A.md) · [Siatka potęgowa](ALFA_CCXXVI.md) · [Maksimum wewnętrzne](ALFA_CXXXVI.md) · [Klasy](ALFA_CCXXIV.md) · [Test](check_alfa_ccxxv.py)

**Wniosek warunkowy.** Przy wejściach z (226.1) oraz [CXXXV](ALFA_CXXXV.md)–[CXXXVI](ALFA_CXXXVI.md) nie da się przedłużyć wzoru z (176.3) na dowolną gęstą siatkę, zachowując pomiar wyłącznie przez największy moment każdego bloku. Nawet przy tej samej liście wag i wszystkich współczynnikach dowolnie bliskich 1 granica poprawki może zmieniać się w całym poniższym przedziale.

## 1. Konstrukcja

Ustalmy $0<k<1/2$, $0<s<\sigma_k$, $c_s=\mathcal M_k(s)$ jak w (226.1). Dla każdego $H\in[c_s,\mathcal C(k)]$, dowolnego $\epsilon>0$ i dowolnego skończonego początkowego odcinka indeksów istnieją stałe $d_j\ge0$, na tym odcinku równe zeru, z
$$
 \sum_j d_j<\epsilon,\quad
 f(t)=\sum_{j\ge1}(1+d_j)\exp(-j^s e^{t^k}),\qquad
 \lim_{r\to\infty} E_r(f)=H .\tag{227.1}
$$
W szczególności $m_f(r)/r\to2$ i $\sup_{t\ge0}|f(t)-f_s(t)|<\epsilon$. Dla $H=c_s$ stosujemy (226.1) z $d_j=0$. Dla $H>c_s$ mamy jedno $b\in(s,\sigma_k]$ z $R_k(b)=H$ przez (77.4), także gdy $c_s=0$. Wybieramy
$$
 j_n=\lceil e^{n/s}\rceil,\quad u_n=s\log j_n,\quad
 D_n=e^{u_n/b},\quad d_{j_n}=e^{-D_n}\quad(n\ge n_0), \tag{227.2}
$$
z zerem poza tą listą. Mamy $0\le u_n-n\le s e^{-n/s}$ i $d_{j_n}\le \exp(-e^{n/b})$. Wystarczy zwiększyć $n_0$. Spełnione są warunki XXXV, w tym (35.2) z pierwszą pochodną ujemną. Funkcja i współczynniki są ustalone przed przejściem do granicy po $r$.

## 2. Rozdzielenie w jednej macierzy

Nie sumujemy minimów dwóch funkcji. Macierz odniesienia $M^\circ$ z XLIV, jej odwracalność, interpolację przy $X_c$ i część poza środkowym odcinkiem bierzemy dla **całego** $f$. W środkowym odcinku na wejściu $\Im z=P-\delta_0$ z LXXIX §2 szereg jest normalnie zbieżny. Tam w całce na każdy wpis wydzielamy

- szereg o współczynnikach 1, traktowany przez rozcięcie $j<J$ i $H_J$ z CCXV,
- pojedyncze wyrazy o współczynnikach $d_{j_n}$, także gdy indeks $j_n$ należy do ogona pierwszej części.

Jest to dokładna liniowa tożsamość dla gęstości. Obie drogi mają wspólne końce i używają tego samego działania $A$. Pierwsza waga ma współczynnik 1. Dla $C=kL(1-p/q)\ge c_s+\eta$ w ograniczonym zakresie i $\theta\to\theta_0<1$ **cały pierwszy składnik po deformacji** ma wariację $O(e^{-cR})$ przez [CCXXVI §1](ALFA_CCXXVI.md), $R=q/T$, $T=\log q$. Dowód tej osłony używa tylko działania i dróg środkowych. Można dobrać wspólny $X_c$, przedziały $I_0,I_1$, małe $\delta_0$ i wysokość dużego przesunięcia z LXXIX §2, gdyż wymagania na końcach wynikają z tych samych dwóch ścisłych nierówności (44.2). Osłony zewnętrzne i osłonę jądra dla argumentów mieszanych stosujemy do pełnej macierzy. Potrzeba tu osłony pierwszego składnika przy rzeczywistych danych. Wybór maksimum i różniczkowanie w zespolonym czasie poniżej dotyczą wyłącznie drugiego składnika.

Dla tej drugiej listy $u_{n+1}-u_n\ge1/2$ od pewnego miejsca, $u_{n+1}/u_n\to1$, $\log(1+D_n)/u_n\to 1/b$. Do wysokości $T$ mamy $O(T)$ punktów. Spełnione są więc (134.1), (134.2), (134.4) **na wydzielonej liście**. Nie zakładamy izolacji $j_n$ od kopii tego samego indeksu w pierwszym składniku. W dalszej interpolacji pierwszy składnik jest już w reszcie o wykładniczo małej wariacji.

## 3. Obie granice

**Góra.** Dla $C\ge H+\eta$ w pasie z §2 pierwszy składnik ma ścisły zapas. Dla drugiego stosujemy (79.2) przy $x_n=u_n/T$. Na zwartej karcie dla każdej granicy $x_n\to x\le b$ mamy $R_k(x)\le H$. Dla $x>b$ istnieje $\xi>0$ z $D_n\ge q^{1+\xi/b}$ od pewnego miejsca. Koszt dominuje wtedy część rzędu $R$. Argument przez podciągi z LXXIX §3 daje jednostajny ubytek w obu przypadkach. Na końcach i dla pozostałych czasów i rozmiarów działają LXXIX §2–3 oraz XXXIV–XXXVIII dla pełnego $f$. Stąd $\limsup E_r\le H$.

**Dół.** Ustalamy $0<6\eta<H-c_s$ i $q=\lfloor r+r(H-3\eta)/(k\log r)\rfloor$. W obu poniższych konstrukcjach bierzemy $C_b(\theta)>H-\eta$ i perturbację poziomu tak małą, że $C\ge H-2\eta$. Warunek §2 ma zapas także po zmianach $O(1/q)$ czasu i $O(1)$ rozmiaru. Dla lokalnej sumy używamy dokładnie
$$
 I(\theta,a)=\sum_{n\ {\rm na\ karcie}} e^{-D_n} W_1(x_n,\theta).
$$
Przy $b<\sigma_k$ wybieramy kartę wokół $b$ i $C_b(\theta)=B(b,0,\theta)$ jak w CCXXVI §2. Mamy $G_x(b,H,0)>0$. Na karcie dla $x_n\le b$ masa znormalizowana przez $e^{-\mathcal P(b,\theta)}$ ma z (131.1)–(131.2) osłonę $e^{O(T)}$ także na małym dysku zmiennej $z=T(\theta-\theta_b)$. Dla $x_n>b$ otrzymujemy $e^{-q+O(R)}$ przez $D_n>q$ i górną osłonę na $\Re\mathcal P_x/R$. Wybieramy $n_*=\lfloor bT-K\log T\rfloor$ ze stałym $K>2b$. Wtedy $x_*=b-O(\log T/T)$ i $D_*\le 2q/T^2$. Wielomian Lagrange'a o wartości 1 w $x_*$ i 0 na wszystkich pozostałych punktach karty kosztuje na dysku $e^{O(T\log T)}$, bo odstępy wynoszą co najmniej $1/(2T)$. Z (131.1)–(131.2) norma funkcjonału po normalizacji jest zatem co najmniej
$$
 \exp(-O(R\log T/T)-O(q/T^2)-O(T\log T))=e^{-o(R)} .
$$
Stosujemy (130.4) i [CXXXIII §§2–3](ALFA_CXXXIII.md). Po lewej poza kartą obowiązuje ścisły zapas przez (77.4) i wybór małego czasu po ustaleniu karty. Po prawej działa koszt $D_n$ lub osłona końcowa. Otrzymujemy (129.1), a po zamrożeniu (124.3).

Przy $b=\sigma_k$ stosujemy [CXXXVI §§2–4](ALFA_CXXXVI.md). Mały **dodatni** czas przesuwa maksimum $x_b(\theta)$ ściśle poniżej $b$ przez (60.3). Prawy koniec karty dobieramy poniżej $b$. Przy ustalonym małym obniżeniu poziomu i maksimum $x_0$ z CXXXVI §2 wybieramy $n_*=\lfloor T x_0\rfloor$. Mamy $x_*=x_0+O(1/T)$ i $D_*=O(q^{x_0/b})=o(R)$. Ta sama interpolacja kosztuje $e^{O(T\log T)}$. Ubytek w rzeczywistym działaniu wynosi $o(R)$ z (79.2). Przy zespolonym czasie obowiązuje kwadratowa osłona (135.2). Daje to (136.1), potem wybór schodkowy obniżenia, (129.1) i (124.3) z CXXXVI §4. W tym przypadku nie stosujemy dodatniej dolnej granicy pochodnej po $x$ przy maksimum.

W obu przypadkach (125.4) dotyczy lokalnej listy. Po zaokrągleniu pozostała część, wraz z pierwszym składnikiem z §2, ma wariację $O(e^{-cR})$. Dla każdej zmiennej z reszty w sumie CXXVI §1 koszt jądra jest co najwyżej $O(T^{2D})$ po podziale wiersza i kolumny. Zatem wszystkie wyrazy z resztą dają łącznie $o(1)$ przez tę samą zbieżną majorantę. W (126.2) dla dwóch czasów używamy jednego $M^\circ$ w sensie tej samej ciągłej odwracalnej rodziny dla $f$, przy tej samej parze liczb całkowitych. Dostajemy $m_f(r)>2q$, więc $\liminf E_r\ge H-3\eta$. Granica po $\eta$ kończy (227.1).

## 4. Jaki pomiar zawodzi

Dla wszystkich powyższych ciągów w każdym niepustym bloku z CLXXVI mamy $\Lambda_B(1)\ge1$, więc $D_B=0$ bez względu na $H$. Położenia $s\log j/\log r$ przybliżają każdy punkt $(0,1)$, a szerokości bloków zmierzają do zera. Dosłowne użycie tego profilu bez (176.1) dałoby zawsze $\mathcal C(k)$. Już przypadek $d_j=0$ daje $c_s<\mathcal C(k)$. To wskazuje, dlaczego na takiej siatce trzeba uwzględnić rozkład współczynników w ogonie. Nie narusza to (218.1), które zakłada (176.1).

| Przykład dla $k=1/4$, $s=1/6$ | Wykładnik liczności | Granica $E_r$ przy podanych założeniach |
|---|---|---|
| $j^s$, wszystkie współczynniki 1 | 6 | $0.23969349\ldots$ |
| Te same wagi, (227.2) z $b=1/4$ | 6 | $0.25480494\ldots$ |
| Te same wagi, (227.2) z $b=\sigma_k$ | 6 | $0.26755266\ldots$ |
| Skupiska z (214.2), $N_n=\lceil e^{n/s}\rceil$, współczynniki 1 | 6 | $0.26755266\ldots$ |

Przy $k=0.45$, $s=0.1$ mamy $c_s=0$ i również otwiera się przedział dodatnich poprawek. Wynik dotyczy ustalonej funkcji przy $r\to\infty$. Nie daje wspólnego rzędu początkowego przy $\epsilon\downarrow0$, nie klasyfikuje wszystkich gęstych szeregów i nie określa następnego wyrazu przy $c_s=0$.
