# Alfa CXXVII · warunek odstępu bez gładkiej siatki

17 grudnia 2026 · [Punkty 2 i 5](STATUS.md#kolejnosc) · [Wybór czasu](ALFA_XCIV.md) · [Granica dla gładkiej siatki](ALFA_CXXI.md) · [Test](check_alfa_cxxvii.py)

**Twierdzenie CXXVII.1, projekt rozszerzenia.** Niech $Y=e^{t^k}$, $0<k<1/2$. Przyjmijmy dodatniość i wzrost z XXXV dla szeregu
$$
 f(t)=e^{-Y}+\sum_i \epsilon_i\exp(-D_i-e^{u_i}Y),\qquad
 \epsilon_i\in\{-1,1\},\quad D_i\ge0,\quad 0<u_i\uparrow\infty .
$$
Opuszczamy współczynniki zerowe. Niech
$$
 \Gamma=\liminf_i\frac{\log(1+D_i)}{u_i}<\infty,\qquad
 0<s=1/\Gamma<\sigma_k,\quad c=R_k(s)>0 .
$$
Zakładamy dwa warunki.

1. Istnieje podciąg $i_j$ z $u_{i_{j+1}}/u_{i_j}\to1$ oraz $\log(1+D_{i_j})/u_{i_j}\to\Gamma$.
2. Dla wszystkich różnych dostatecznie późnych indeksów
$$
 (1+\max(D_i,D_j))\,|u_i-u_j|\ge c_0>0 .\tag{127.1}
$$

Przy tych samych założeniach konturowych co w CXXI mamy
$$
 \boxed{E_r\to R_k(s).}\tag{127.2}
$$
Nie zakładamy gładkości ani monotoniczności kosztów. (127.1) porównuje punkty **po ograniczeniu kosztu**. Sam warunek $\tau/\Gamma=1$ w (85.1) nie implikuje (127.1). Jeśli granica kosztów w (85.1) istnieje i $u_{i+1}/u_i\to1$, warunek 1 jest automatyczny.

**Relacja do CXXI.** Tam $D_i=n\ell(\log n)-\log|d_n|$ dla niezerowych mnożników, $u_i=b(\log n)$. Z $b'\to s$ mamy $u_j-u_i\ge(s/2)\log(n_j/n_i)\ge(s/2)(n_j-n_i)/n_j$, a $D_j\ge l_0 n_j$. To daje (127.1). W każdym przedziale $[2^l,2^{l+1})$ można dla dużych $l$ wziąć jedno $n$ z $|d_n|$ oddzielonym od 0, np. z wewnętrznego przedziału o stałym ilorazie końców przez (121.1). To daje warunek 1. Poniżej przedstawiamy drugie podejście do wydobycia pojedynczego współczynnika. Używa ono dłuższego przedziału czasów.

## 1. Największa wysokość na stałym zakresie

Zachowujemy $\eta,q,T,R=q/T$ z CXXI §1. Górna granica wynika z (79.1) i (77.5). W istocie $x_i=u_i/T$ powyżej $s$ o ustaloną stałą daje $D_i\gg q^{1+\xi}$ z pewnym $\xi>0$. Na pozostałej części stosujemy wzrost $R_k$ do $\sigma_k$ i zmniejszamy stałą. Przy $x_i\to1$ wystarcza $v_x R_k(x)\le\pi/2$ jak w C §1.

Wybieramy mały stały przedział dodatnich czasów $I=[\theta_b-d,\theta_b+d]$ z zapasami z CXXI, w szczególności $g'=dG_x(s,C_b(\theta),\theta)/d\theta$ oddzielone od 0. Niech
$$
 P(\theta)=4(\theta-\theta_b)^2/d^2,\quad
 C_a(\theta)=C_b(\theta)+\delta(P(\theta)-a),\qquad -1\le a\le1,
 \qquad \lambda_a=1-\frac{C_a}{kL(q,\theta)} .
$$
Tym razem $\delta\downarrow0$ wybieramy dostatecznie wolno. Część analityczna bez kosztu to $\mathcal P(x,\theta)=q F_*(x,C_a(\theta),\theta)$ w notacji CXXI, a
$$
 h_i(\theta)=\mathcal P(x_i,\theta)-D_i,\qquad
 H_i=\Re h_i/R .
$$
Parametr $a$ i $\delta$ są tu pominięte w zapisie. Na małej stałej karcie $|x_i-s|\le h$ mamy
$$
 \max_i H_i(\theta)
   =\frac2k v(s,\theta)\,\delta(a-P(\theta))+o(\delta)
 \tag{127.3}
$$
jednostajnie w $\theta\in I$ i $a$. Tutaj $\tanh v(s,\theta)=(1-(1-s)^{1/k})/(1-\theta)$. Dla każdego ustalonego małego $\delta\ge0$ błąd jest $o(1)$ przez (79.2) i następujące dwa porównania.

- Dla dowolnego małego stałego $\xi>0$ mamy indeks z $s-2\xi<x_i<s-\xi$ i $D_i=o(R)$ przez warunek 1. Po wysłaniu $\xi$ do zera daje to wysokość w $s$ z kosztem 0 jako dolną granicę.
- Przy $x_i>s+\xi$ koszt dominuje. Na pozostałej części używamy $\Re\mathcal P_x/R\ge c_1>0$, więc nie przekroczymy wartości bez kosztu w $s$ o więcej niż $O(\xi)$. Graniczna wartość w $s$ to prawa strona (127.3) bez błędu, bo $G$ jest afiniczna w $C$.

Oba argumenty działają jednostajnie po $0\le\delta\le\delta_1$ przy małym stałym $\delta_1$. Jeśli wspólny błąd to $\epsilon_q\to0$, wystarcza $\delta\ge\sqrt{\epsilon_q}+T^{-1/2}$ dążące do 0. Można je jeszcze spowolnić w CXXVIII. Wszystkie ciągi indeksów o stracie $o(1)$ w $H_i$ względem maksimum mają $x_i\to s$ i $D_i/R\to0$. Poza tą kartą obowiązują zapasy CXXII §4, teraz z warunku na $\Gamma$ i LXXXV §1.

## 2. Czas z kwadratową stratą

Bierzemy $a=1$. Na środkowym przedziale $|\theta-\theta_b|\le d/4$ najwyższa wartość jest $\gtrsim\delta$. Drugie pochodne $H_i$ są wspólnie ograniczone na karcie przez (79.2), bo stałe koszty nie są różniczkowane. Wybieramy $\theta_0$ wewnątrz tego przedziału z osłoną (94.1) dla $\max_i H_i$. Stałe są jednostajne w $q,\delta$ przez XCIV §2. Niech $i=*$ oznacza indeks realizujący maksimum. Na całej karcie
$$
 \left|\partial_x\partial_\theta\Re\mathcal P/R\right|\ge c_2>0
$$
ze stałym znakiem, po zmniejszeniu $h$. W $s$ granicą jest $2g'/k$, a $\delta\to0$. W porównaniu z (94.1) przyrosty kosztu nie występują. Otrzymujemy
$$
 \Re(h_i(\theta_0)-h_*(\theta_0))\le -c_3 R |x_i-x_*|^2 .
 \tag{127.4}
$$
Rzeczywiście rozwinięcie w obie strony do odległości rzędu pierwiastka straty w $H_i$ ogranicza różnicę pochodnych przez stałą razy ten pierwiastek. Dla dużej straty używamy ograniczenia średnicy karty. Pochodna mieszana daje (127.4). W szczególności zwycięzca jest jeden. W tym kroku porównujemy funkcje wysokości przy wspólnym $C_a$, nie progi wyznaczane osobno dla każdego indeksu.

W [CXXVIII](ALFA_CXXVIII.md) wykorzystamy rozdzielenie częstości $q|x_i-x_j|=R|u_i-u_j|$ na zespolonej krzywej. Na końcu [CXXIX](ALFA_CXXIX.md) wraca do przedziału długości $O(1/T)$ na potrzeby (120.1).
