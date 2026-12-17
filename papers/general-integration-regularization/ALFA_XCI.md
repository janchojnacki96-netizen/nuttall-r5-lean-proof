# Alfa XCI · jak rozdzielić i ponownie połączyć bliskie wagi

17 grudnia 2026 · [Punkty 2 i 5](STATUS.md#kolejnosc) · [Dane grup](ALFA_LXXVIII.md) · [Użycie](ALFA_XCII.md) · [Test](check_alfa_xci.py)

**Lemat algebraiczny.** Poniższe osłony nie korzystają z hipotez o znakach wyznaczników. W szczególności nie wymagają dolnego ograniczenia na odległości wewnątrz grupy. Zapis $\exp(q^{o(1)})$ w osłonie oznacza, że logarytm kosztu jest $O_\eta(q^\eta)$ dla każdego $\eta>0$.

## 1. Dane początkowe i przesunięcie punktu

Dla $B(z)=\sum_j p_j(z)e^{-h_jz}$, $N=\sum_j(1+d_j)$, $\deg p_j\le d_j$, $|h_j|\le H$, piszmy
$$
 J(B,z)=\max_{0\le i<N}|B^{(i)}(z)|,\qquad
 E(B)=\max_{0\le i<N}|B^{(i)}(0)|/i! .
$$
Oba pomiary przy zerze różnią się czynnikiem co najwyżej $N!$. Wypiszmy $h_1,\ldots,h_N$ z krotnościami, w dowolnej kolejności. Składowe $b_i=\prod_{j=1}^i(\partial_z+h_j)B$, $0\le i<N$, spełniają
$$
 b_i'=-h_{i+1}b_i+b_{i+1},\qquad b_N=0 .
$$
Przejście od pochodnych do $b_i$ i odwrotne kosztują w normie maksimum co najwyżej $(1+H)^N$ w każdą stronę. Dla przejścia odwrotnego wystarczy iterować wzór na $b_i'$ do rzędu $N-1$. Wzdłuż odcinka o przyroście $w$ kolejne całkowania dają
$$
 J(B,z+w)\le (1+H)^{2N}e^{\max_j \Re(-h_j w)}
 \sum_{i<N}\frac{|w|^i}{i!}\,J(B,z).
\tag{91.1}
$$
Rzeczywiście wykładnik pod całką jest kombinacją wypukłą wykładników na całym odcinku, a sympleks ma objętość $1/i!$. Można odwrócić odcinek. W szczególności przy $H=q^{o(1)}$, $N=q^{o(1)}$ i $|w|\le q^{O(1)}$ cały koszt poza widocznym wykładnikiem jest $\exp(q^{o(1)})$.

## 2. Odzyskanie danych jednej części

Niech $I$ będzie zbiorem całych węzłów, $B_I$ odpowiadającą sumą. Zakładamy $|h_i-h_j|\ge g>0$ tylko dla $i\in I$, $j\notin I$. Kładziemy $g\le1$ przez ewentualne zmniejszenie. Wtedy
$$
 J(B_I,z)\le
 \exp\big(C N^2\log(2+H+1/g)\big)\,J(B,z).
\tag{91.2}
$$
Po lewej używamy liczby danych $N_I$. Stosujemy do $B$ operator $P=\prod_{j\notin I}(\partial_z+h_j)$ z krotnościami. Zostaje $P B_I$, którego pierwsze $N_I$ pochodnych kosztują co najwyżej $(1+H)^N J(B,z)$. Na wektorze $b$ dla $I$ operator $\partial_z+h_j$ działa macierzą górną dwudiagonalną z przekątną $h_j-h_i$ i jedynkami nad przekątną. Rozwiązanie od końca kosztuje najwyżej $N_I g^{-N_I}$ na jeden czynnik. Po cofnięciu zmiany bazy dostajemy (91.2). Pokrywa to także krotności. Nie odwracamy różnic między węzłami należącymi do $I$.

Podział na części z wzajemnymi odstępami $\ge q^{-O(1)}$ przy $N=q^{o(1)}$ daje więc
$$
 \log E(B)=\max_I\log E(B_I)+O(q^{o(1)}).
\tag{91.3}
$$
Drugą stronę dostajemy przez sumowanie, wyższe pochodne każdej części do rzędu $N-1$ kosztują najwyżej $(1+H)^{2N}$ przez układ z §1. Zmiana podstawy z $A$ na $A_i$, $a=A_i/A$, ma postać $B_I(z)=e^{-(a-1)z}\widetilde B_I(az)$. Z reguły Leibniza w obu kierunkach wynika koszt $\exp(O(N\log(2+a+a^{-1})))$ dla pochodnych w zerze, a przy $z\ne0$ dodatkowo dokładny czynnik $|e^{-(a-1)z}|$. To uzasadnia (91.3) również dla części mierzonych w swoich podstawach przy $a+a^{-1}\le q^{O(1)}$.

## 3. Zastosowanie do szerokości

Dla ustalonego $r\sim q$ podzielmy uporządkowane wagi na odcinku $0<u=\log(a/a_1)\le\log r$ w miejscach, gdzie kolejne $u$ różnią się o **co najmniej $1/r$**. W części z $q^{o(1)}$ wag każda tak uzyskana grupa ma szerokość względną $q^{-1+o(1)}$. Używamy jej danych (78.2), ze stałym $d_j=d_0$. Dla $|z|\le Kq$ z (91.1)
$$
 |B(z)|\le \exp(-D+q^{o(1)}).
\tag{91.4}
$$
Wykorzystaliśmy wzrost współczynników z XXXV. Na dalszym ogonie wolno pozostawić składniki osobno. Granica odcięcia jest poza każdym zwartym podprzedziałem $0<u/\log r<1$.

Jeśli cały szereg spełnia
$$
 \log\big(1+\#\{j:0<\log(a_j/a_1)\le U\}\big)=o(U),
\tag{91.5}
$$
podział ten można stosować na całym odcinku. Nie wymaga zadanych wcześniej grup. Jeżeli mamy już podział o szerokości $w_n\to0$ i odstępach między **ostatnią wagą i pierwszą wagą następnej grupy** spełniających (80.1), to na każdym zwartym zakresie $0<u/\log r<1$ nowy podział tylko rozdrabnia stary. Przez (91.3) minimalny koszt nowych części różni się od starego o $q^{o(1)}$. Ich $u/\log r$ różnią się o $o(1)$. Stąd różnica profili (77.5) jest $o(1)$, przez porównanie kandydatów powyżej $B_k+\eta$ i następnie $\eta\downarrow0$. W wersji (78.3) zgodne znaki dają porównanie z (78.2) z czynnikiem ograniczonym, przez §1 LXXVIII i sumowanie szeregu wykładniczego. Rozstaw samych środków nie gwarantuje tutaj rozstawu granic grup.

**Ważna różnica.** Dla dużego $q$ nie wystarcza (91.4) jako dolne oszacowanie amplitudy w siodle. W [XCII](ALFA_XCII.md) stosujemy (91.2) w punkcie zespolonym, a następnie dobieramy czas. Tam dodatkowe połączenie kilku grup może mieć szerokość znacznie większą niż $1/r$.
