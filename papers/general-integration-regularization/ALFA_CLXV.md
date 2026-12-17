# Alfa CLXV · druga poprawka dla pojedynczej wagi przy końcu

17 grudnia 2026 · B · [Siodło](ALFA_CLXIV.md) · [Górna granica](ALFA_CLXIII.md) · [Problem pełnego profilu](ALFA_CLVIII.md)

**Projekt twierdzenia.** Dla ustalonego szeregu $f(t)=e^{-Y}+\sum_i e^{-\exp(u_i)Y}$, $Y=\exp(t^k)$, $u_1=4$, $u_{i+1}=u_i^2$, $k_c\le k<1/2$, na ciągach z CLXIV, przy $0<\lambda\le1/2$, otrzymujemy
$$
 \boxed{W^2(E_{r_i}-J(r_i))\ \longrightarrow\ 
       \max(0,\Psi(\lambda)).}\tag{165.1}
$$
Przy każdym ustalonym $\lambda>1/2$ mamy
$$
 \Psi(1/2)\le\liminf W^2(E_{r_i}-J)
 \le\limsup W^2(E_{r_i}-J)\le \Psi(\lambda).\tag{165.2}
$$
W [CLXVII](ALFA_CLXVII.md) zaostrzamy (165.2) do równości przy użyciu dwóch siodeł zespolonych. W szczególności $E_{r_i}\sim1/W$ w całej tej warstwie. Wynik opiera się na wejściach CXIX, (101.2) i przejściu CLXIV. Nie jest twierdzeniem dla każdego taniego ogona.

## 1. Wspólne osłony

Wcześniejsze grupy mają $u_j/T=O(T^{-1/2})$, $M_d=O(T^{-1/2})$ lub zero. Późniejsze mają $A_j>r^3$. Z CLXIII przy $\lambda'>\lambda$ i ciągłości po $\lambda'\downarrow\lambda$ otrzymujemy górne granice. Przy $\lambda<c_{\rm v}$ działa CLVII, z dokładnym zaokrągleniem i $E=J+O(T/r)$.

Dla dolnych granic bierzemy $p,q,b,N,\theta=z b^2$ z CLXIV. Na poziomach z dowolnym stałym $h$ nadal $kL(1-p/q)\sim1/W$. Wcześniejsze grupy mają na prostokącie CXIX próg co najwyżej $O(T^{-1/2}+W/T)$ w zerze, a przy dodatnim czasie jego zmianę kontroluje (89.3). Zachowujemy więc zapas $\gtrsim1/W$ i (105.5) dla ich kart. Ten argument używa porównania $C_r-P_r$, niezależnie od znaku $h$. Skok traktujemy osobno. Przy $h<0$ na promieniu $q d_0=O(N)$ i tutaj $A_i=r^{1-o(1)}$ może być mniejsze od $N$. Dlatego nie używamy bezwzględnej zamiany z CLVII. W obu przypadkach wystarcza bezpośrednio skok zatrzymanej sumy do $i-1$, której pierwszy współczynnik to
$$
 \beta_i=-e^{-1}-\sum_{j<i} A_j e^{-A_j}\ \longrightarrow\ \beta<0 .
$$
Na stałym małym dysku są jednostajne osłony pochodnych przez XXXV, stąd względna osłona Taylora z XXXVII §5 z $\mu=k$ i $\beta_i$ działa bez żadnego błędu bezwzględnej zamiany. Dalej używamy CXVIII §2 dla zatrzymanej sumy. W szczególności ta sama macierz odniesienia z pierwszej wagi służy do porównania wszystkich czasów.

## 2. Dolna granica przy $\lambda>c_{\rm v}$

Ustalamy $0<h<\Psi(\min(\lambda,1/2))$. Wybieramy
$$
 c_{\rm v}<\mu_1<\mu_2<\min(\lambda,1/2),\qquad
 \Psi(\mu_1)<h<\Psi(\mu_2).
$$
Funkcja $\Psi$ jest ściśle rosnąca przez CLXIII, z pochodną $a/2$ na pierwszej gałęzi. Dla $z\in[\lambda-\mu_2,\lambda-\mu_1]$ skok jest wykładniczo mały, bo $d_0/b=-2h+o(1)$ z (38.2) i $s/b=1+h/W+o(1)$. Przy dodatnim czasie używamy (38.3). Późniejsze grupy są zaniedbywalne na osi przez CLVI. W CLXIV (164.4) przy jednym końcu daje $L_i\to0$, a przy drugim $L_i\to\infty$. Wybieramy we wnętrzu $L_i=2$. Z (164.5) przy parzystym $p$ mamy znaki przeciwne w tym czasie i na końcu o małej masie. Odniesienie jest rzeczywiste, ciągłe i odwracalne między nimi. Zatem jeden z testów $T_{p,2q}$ jest ujemny. Przez dziedziczenie znaku $m_f(r)>2q$, czyli $\liminf W^2(E_r-J)\ge h$. Zwiększamy $h$ do wskazanej granicy. Dotyczy to również $\lambda=1/2$ bez przyjmowania niezerowej krzywizny w samym punkcie połączenia.

## 3. Styk $\lambda=c_{\rm v}$

Bierzemy $h=-\gamma$ z małym stałym $\gamma>0$. Teraz $z\in[\gamma,3\gamma]$. Bieżący składnik jest mały na całym przedziale, bo
$$
 \Psi(c_{\rm v}-z)+\gamma\le \Psi(c_{\rm v}-\gamma)+\gamma<0
$$
dla małego $\gamma$ przez $\Psi'(c_{\rm v})=a_0/2>1$. Stosujemy CLXIV §§1–2.

Na promieniu skoku $u=v/b$ wykładnik po podzieleniu przez $N$ wynosi
$$
 (D_\theta(v/b)-(v/b)\rho)/b
 =2(1+\gamma)-2\log v-2/v-zv+o(1),
 \qquad \rho=\theta/(1-\theta).
$$
Rozwinięcie na zwartych przedziałach $v>0$ ma trzy pochodne przez (36.3). Maksimum graniczne jest jedyne i niedegenerowane przy $v_z=2/(1+\sqrt{1+2z})$. Jest globalne także w sensie lokalizacji dla dokładnych faz. Na zwartym początku w $u$ mamy ujemny zapas z XXXVIII. Dla dużego $u$ poza zwartą kartą w $v$ z (36.3) mamy górną osłonę $C-2(s/b)\log v-1/v-zv$ po podzieleniu przez $b$, ponieważ $O(1/u^2)$ pochłania połowa wyrazu $-2/u$. Na nieskończoności zachowujemy połowę liniowego zaniku. Zatem wystarcza jedna zwarta karta, na której pochodne zapewniają jedyne dokładne maksimum $\widehat v$ dla dużych rzędów. Wartość graniczna maksimum to $2\gamma-z+O(z^2)$, dodatnia przy $\gamma$ i ujemna przy $3\gamma$.

W (37.1) używamy $\beta_i$ z §1. Na karcie po wyłączeniu $e^{-qu\rho}$ całka z części urojonej ma postać
$$
 (1+o(1))\beta_i\sin(\pi k)
 \frac{(T_0(1-\theta))^k\Gamma(1+k)}{(qu)^{1+k}},
$$
jednostajnie przez podstawienie $qu(x-\rho)$ w zmiennej odległości od początku ujemnego cięcia i CXVIII §2. Tutaj $N_0=1$, a długość cięcia po odjęciu $\rho$ jest rzędu $\varepsilon^2$, bo $b=o(\varepsilon)$. Na stałej karcie wokół $v_z$ całkujemy dokładną miarę skoku z wagą $\kappa(v/b)$ i bierzemy moduł wyniku. Jest to funkcja ciągła w $z$ przy wspólnych końcach karty. Logarytm podzielony przez $N$ dąży do wskazanej wartości maksimum, bo prefaktory kosztują $O(T)$ w logarytmie, a znak na karcie jest stały. Wybieramy wartość 2 między końcami. Wtedy poza oknem $|v-\widehat v|\le N^{-2/5}$ tracimy $cN^{1/5}$ przez krzywiznę, a w oknie wariacja jest $O(b^{-2})$. Dla parzystego $p$ miara jest dodatnia przez $(-1)^{p+1}\beta_i>0$ w (37.1). Z (36.9) i argumentu jednego okna CLXIV iloraz wynosi $1-2+o(1)$, a przy $3\gamma$ wynosi $1+o(1)$. Dostajemy $\liminf W^2(E_r-J)\ge-\gamma$. Przejście $\gamma\downarrow0$ kończy (165.1).
