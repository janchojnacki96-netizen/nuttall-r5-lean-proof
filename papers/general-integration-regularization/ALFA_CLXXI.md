# Alfa CLXXI · remis z częścią wewnętrzną

17 grudnia 2026 · B · [Dane](ALFA_CLXVIII.md) · [Interferencja](ALFA_CLXX.md) · [Granica ogólna](ALFA_CLXXV.md)

Niech $k_c\le k<1/2$, $Y=e^{t^k}$, $f=e^{-Y}+\sum_j e^{-\exp(u_j)Y}$, gdzie $u_j>0$ rosną i spełniają (91.5). Używamy stałych grup XCIX, każda ma koszt 0. Piszemy $T=\log r$, $W=\log T$, $J=kT(q_J/r-1)$, $q_J=X_f(r)/2$, $b=1-r/q_J$. Ustalamy $\sigma_k<d<1$ dostatecznie bliskie 1. Zatrzymujemy grupy zaczynające się do $dT$ i liczymy na nich $M_d$ z (77.5). Dla **pojedynczych** wag z grup usuniętych piszemy
$$
 Z_j=(1-u_j/T)_+^{1/k},\qquad c^2=\max Z_j,\qquad \lambda_r=c^2/b^2.
$$
Puste maksimum to 0. Badamy ciągi $M(r)\to0$. Mamy $c\to0$, bo na każdym zwartym przedziale $[d,d']$ z $d'<1$ funkcja $R_k$ ma minimum dodatnie, a największe $Z$ występuje na początku grupy.

## 1. Późniejszy czas w dolnej granicy

Niech $V=W$ przy ograniczonej $\lambda_r$, zaś $V=U=\log(\sqrt2/c)$ przy $\lambda_r\to\infty$. Jeżeli $M_d\ge\eta/V$ przy stałym $\eta>0$, to
$$
 E_r\ge M_d-o(V^{-2}).\tag{171.1}
$$
Bierzemy $q=\lfloor r+r(M_d-V^{-3})/(kT)\rfloor$ oraz $a=\max(c,T^{-1})$. Mamy $V\le W+\log W+O(1)$, $a=o(V^{-3})$. Na przedziale $\theta\in[a,2a]$ wszystkie usunięte składniki spełniają
$$
 \log(A_jY/r)\ge L a^k-Tc^{2k}\gg W
$$
w zmiennej osi z (36.1), bo $c^2\le a^2$, $T a^k\ge T^{1-k}$. Liczymy je bez interpolacji na drodze $K+\varepsilon^5$ z pionami, jak w CXVIII. Zanik z CLVI §3 pochłania $O(q)$ na ograniczonej części osi oraz koszt na ogonie, gdzie używamy $Y>r^2$. Dla zatrzymanej sumy skok w (37.1) znika dokładnie przez $\theta\gg\varepsilon^2$.

Na zatrzymanym prostokącie (89.3) i CXIX §1 dają maksymalny próg $M_d+O(W/T+a)$, gdyż jest dodatni z zapasem i pochodne po czasie są ograniczone. Wartość $kL(1-r/q)$ jest od niego mniejsza o $(1+o(1))V^{-3}$. Wybieramy czas jak w XCII §1, teraz w środkowej połowie $[a,2a]$. Zbiór usunięty przez (89.6) ma długość $O(q^{-\xi})$ z pewnym $\xi>0$ po zsumowaniu $q^{o(1)}$ par, a $q^{-1/5}=o(a)$. Dalszy wybór XCII na przedziale promienia $q^{-1/5}$ nie używa odległości od zera poza zawieraniem w zakresie (89.3) i (89.6). Wszystkie grupy są pierwszego rodzaju.

Z (93.3)–(93.4) przy $p=\lfloor q(1-C_* /(kL_*))\rfloor\le r$ dostajemy przeciwne znaki w tym samym oknie. Rzeczywiście $C_*\gtrsim1/V$, więc zachodzi (36.1). Jeśli położenie zwycięzcy $x_*\to0$, to $k=k_c$ i $x_*\gtrsim1/V$ przez (89.5) oraz $W/T+a=o(1/V)$. Wtedy $Tx_*\to\infty$ i działa (89.7). Przy dodatniej granicy położenia działa LIII jak w CXIX §2. W obu przypadkach skończona zmiana w $p$ jest pokryta przez XCIII §3, a okna mieszczą się w $[a,2a]$. Otrzymujemy $m_f(r)>2q$. To dowodzi (171.1) również gdy w zerze usunięte wagi są zbyt duże.

## 2. Pełny wzór przy ograniczonej skali

Przy $\lambda_r\to\lambda\in[0,\infty)$ i $\Psi_+=\max(0,\Psi)$ z $\Psi_+(0)=0$ otrzymujemy projekt
$$
 E_r=\max\{M_d,J+\Psi_+(\lambda)/W^2\}+o(W^{-2}).\tag{171.2}
$$
Dla $\lambda<c_{\rm v}$ działa CLVII, dla pozostałych górną granicę daje CLXIII przy $\lambda'>\lambda$ i ciągłość. Do dolnej granicy wybieramy podciąg z granicą rozszerzoną $W^2(M_d-J)-\Psi_+(\lambda)$. Jeśli jest nieujemna, stosujemy (171.1). W przeciwnym razie istnieje stałe $\eta>0$ z $M_d\le J+(\Psi_+(\lambda)-\eta)/W^2$.

Przy $\lambda=c_{\rm v}$ bierzemy $h=-\gamma$ z CLXV §3 z $0<\gamma<\eta/3$. Przy $c_{\rm v}<\lambda\le1/2$ bierzemy $h$ dodatnie dostatecznie blisko $\Psi(\lambda)$ od dołu jak w CLXVIII §2, a przy $\lambda>1/2$ cały mały odcinek z CLXX §4. Zawsze $h>\Psi_+(\lambda)-\eta/2$. Na każdym z tych poziomów $C_r(q)-P_r(q)\ge\eta/(3W^2)$ przy zerze przez CXIX. Koszt zmiany czasu $O(b^2)$ jest mniejszy, zapas wystarcza do (105.5). Zatem pozostają w mocy osłony zatrzymanej sumy w CLXVIII §1, również dla $\gamma>0$ ze skokiem samej tej sumy. Wskazane argumenty dają $E_r\ge J+h/W^2-O(T/r)$ dla pewnego dopuszczalnego $h$. Przechodzimy do granicy, po czym zmniejszamy odległość od $\Psi_+(\lambda)$. Nie wymagamy tempa zbieżności $\lambda_r$ ani (168.1).
