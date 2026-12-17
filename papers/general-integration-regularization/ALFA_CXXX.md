# Alfa CXXX · graniczny wykładnik odstępów i małość wykładnicza

17 grudnia 2026 · [Punkty 2, 5 i 8](STATUS.md#kolejnosc) · [Grupy](ALFA_LXXVIII.md) · [Wcześniejszy zakres](ALFA_XCVI.md) · [Lemat wyjściowy](ALFA_CXX.md)

**Twierdzenie CXXX.1, projekt do niezależnego audytu.** Pracujemy przy $0<k<1/2$ z dodatnim szeregiem XXXV §1 zapisanym jak w LXXVIII. Używamy kosztu (78.2) z tamtymi założeniami, w tym $w_i\le e^{-c_0 u_i}$ i $\limsup\log N_i/u_i<1/2$. Przyjmujemy wejścia konturowe LXXIX, w tym XX.2 i XXIII. Niech
$$
 \Gamma=\liminf_i\frac{\log(1+D_i)}{u_i}<\infty,\qquad
 0<s=1/\Gamma<\sigma_k,\qquad c_*=R_k(s)>0 .
$$
Niech $\mathcal N(U)$ będzie liczbą **wszystkich pojedynczych wag** w grupach o $u_i\le U$. Zakładamy
$$
 \limsup_{U\to\infty}\frac{\log\mathcal N(U)}{U}\le\Gamma .\tag{130.1}
$$
Na pewnym podciągu grup $i=i_j$ wymagamy
$$
 \frac{u_{i_{j+1}}}{u_{i_j}}\to1,\qquad
 \frac{\log(1+D_{i_j})}{u_{i_j}}\to\Gamma,\qquad
 \operatorname{dist}\big([u_i,u_i+\log(1+w_i)],\,\mathcal U_{\ne i}\big)
       \ge e^{-A u_i} \tag{130.2}
$$
z pewnym stałym $A>0$. Tu $\mathcal U_{\ne i}$ to logarytmy $\log(a_j/a_1)$ wag spoza grupy. Odstępy **w środku** grupy mogą być dowolnie małe. Wówczas
$$
 \boxed{\lim_{r\to\infty} E_r=c_* .}\tag{130.3}
$$

**W szczególności domyka to równość w drugim wierszu (96.2)** dla klasy XCVI. Przy $\tau=\Gamma$ w (85.1) liczba środków do $U$ jest $\le\exp((\Gamma+o(1))U)$ przez zsumowanie minimalnych odstępów, liczności grup są ograniczone, a $-\log w_i/u_i$ ma granicę dolną większą od $\Gamma$. Zatem szerokość jest pomijalna względem odstępu do następnego środka, również dla poprzedniej grupy względem odległości do aktualnej. Bierzemy cały ciąg w (130.2) i dowolne $A>\Gamma$ po odrzuceniu początku. Dotyczy to jednomianów i różnic dzielonych z XCVI, a także dowolnych wielomianów i znaków przy tych samych warunkach i koszcie (78.2). Dla $w_i=0$ warunek na szerokość jest automatyczny. Przy $c_*=0$ nie używamy niniejszego dowodu.

**Przykład.** Dla $Y=e^{t^k}$, $u_i=s\log i$, $D_i=i/\log^\alpha i$ z dowolnym stałym rzeczywistym $\alpha$ i dowolnymi znakami w szeregu CXXVII zachodzi (130.3). Wystarczy zacząć dostatecznie późno, bo $\sum_i e^{-D_i}$ jest zbieżny. Dla $\alpha>0$ iloczyn w (127.1) dąży do zera na sąsiadach. Z kolei CXXVII nie wymaga (130.1), np. do rzadziej rozmieszczonych tanich składników można dołączyć dużo bardzo drogich z zachowaniem (127.1).

## 1. Silniejsza wersja CXX

Niech $D$ będzie stałym dyskiem o środku $s$ w zmiennej $x$, a $\Lambda$ dowolnym ograniczonym funkcjonałem liniowym na ograniczonych funkcjach holomorficznych na $D$. Może zależeć od $R$. Dla $z$ w stałym dysku wokół 0 kładziemy
$$
 I_z(g)=\Lambda\big(e^{R\phi(z,\cdot)}g\big).
$$
Faza jest holomorficzna na nieco większym obszarze. Zakładamy $\sup_z\|I_z\|\le e^{o(R)}$, $\partial_z\phi(z,s)=o(1)$ i dolną osłonę ilorazu różnicowego dla $\partial_z\phi$ jak w CXX. Dla każdego stałego $\epsilon>0$ mamy implikację, na dowolnym podciągu,
$$
 \sup_{z\in[-a,a]} |I_z(1)|\le e^{-\epsilon R}
 \quad\Longrightarrow\quad
 \|I_0\|\le e^{-\epsilon' R} \tag{130.4}
$$
z pewnym $\epsilon'>0$. Odcinek jest stały i leży wewnątrz dysku.

**Dowód.** W obu półdyskach CXX §2 harmoniczna miara średnicy jest ograniczona od dołu przez stałą dodatnią dla $|z|\le a/2$. Daje to $S(a/2)\le e^{-c\epsilon R}$ dla dużych $R$. Tożsamość z CXX §3 działa po zastosowaniu $\Lambda$, gdyż różniczkowanie czynnika wykładniczego zachodzi w normie na $D$. W (120.3) bierzemy krok $A_0/R$ ze stałym dostatecznie dużym $A_0$ i iterujemy $\lfloor aR/(3A_0)\rfloor$ razy. Wyrazy skalarne wnoszą najwyżej $2e^{-c\epsilon R}$, ostatni wyraz najwyżej $3^{-\lfloor aR/(3A_0)\rfloor}e^{o(R)}$. To dowodzi (130.4). Wystarcza osłona normy funkcjonału, dopuszczalne są pochodne w punktach wewnętrznych.

## 2. Kolejność dowodu

1. [CXXXI](ALFA_CXXXI.md) opisuje dokładną lokalną sumę jako działanie na jednej wspólnej funkcji analitycznej położenia $x$. Zmienne stopnie i zderzenia trafiają do funkcjonału $\Lambda$.
2. [CXXXII](ALFA_CXXXII.md) buduje test o koszcie dowolnie małym w skali $R$. Zeruje wagi wystarczająco daleko na lewo od $s$, a wspólną potęgą tłumi te blisko $s$. Dzięki (130.4) rzeczywista masa nie może wszędzie być wykładniczo mała po normalizacji.
3. [CXXXIII](ALFA_CXXXIII.md) wybiera wysokość, usuwa normalizację, przenosi wniosek na dokładny kontur i używa CXXV–CXXVI. Omija (127.4) i (128.1)–(128.4).
