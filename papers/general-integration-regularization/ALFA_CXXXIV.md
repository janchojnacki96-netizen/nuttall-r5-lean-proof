# Alfa CXXXIV · kiedy granica istnieje dla gęstych grup

17 grudnia 2026 · [Plan](STATUS.md#kolejnosc) · [Dane](ALFA_LXXVIII.md) · [Wcześniejsze kryterium](ALFA_XCIX.md) · [Funkcjonał](ALFA_CXXXV.md) · [Dowód](ALFA_CXXXVI.md)

**Twierdzenie CXXXIV.1, projekt do niezależnego audytu.** Przyjmujemy XXXV §1 i grupy (78.1) z (78.2), $0<k<1/2$, z przesłankami analizy macierzowej i konturowej LXXIX. W szczególności stopnie wielomianów są wspólnie ograniczone, $\limsup(\log N_i)/u_i<1/2$, $w_i\le e^{-c_0 u_i}$ dla pewnego $c_0>0$ od pewnego miejsca. Znaki w grupie są dowolne przy dodatniości całej funkcji. Piszemy
$$
 \Gamma=\liminf_i\frac{\log(1+D_i)}{u_i},\qquad
 s_*=\min(\sigma_k,1/\Gamma),\qquad
 C_*=\max(0,R_k(s_*)),\qquad
 B_k=\max(0,\pi(1-k)/2-1),
$$
z $1/0=\infty$, $1/\infty=0$. Najpierw rozpatrujemy $C_*>B_k$. W szczególności $s_*>0$. W tym przypadku nakładamy dwa warunki.

1. Dla każdej stałej $0<\xi<s_*$ wymagamy
$$
 \sum_{\substack{u_i\le(s_*-\xi)T\\ D_i\le e^T}} N_i=o(e^T/T^2),\qquad T\to\infty.
 \tag{134.1}
$$
2. Dla dostatecznie późnych grup o $\log(1+D_i)\le (1/s_*+\epsilon_0)u_i$, z pewnymi stałymi $\epsilon_0,A>0$, wymagamy
$$
 \operatorname{dist}([u_i,u_i+\log(1+w_i)],\mathcal U_{\ne i})\ge e^{-A u_i}
 \tag{134.2}
$$
w znaczeniu (130.2). Do samej granicy górnej wystarczy (134.2) na podciągu realizującym $\Gamma$. Do wystarczalności poniżej wystarczy (134.2) na podciągu z (134.4). Nie potrzeba dolnej osłony odstępów wewnątrz grupy.

Wtedy
$$
 \boxed{\limsup_{r\to\infty}E_r=C_*,\qquad
 E_r=\frac{k\log r}{2r}(m_f(r)-2r).}\tag{134.3}
$$
Ponadto **granica istnieje wtedy i tylko wtedy**, gdy jest podciąg grup z
$$
 \frac{u_{i_{j+1}}}{u_{i_j}}\to1,\qquad
 \limsup_j\frac{\log(1+D_{i_j})}{u_{i_j}}\le 1/s_* .
 \tag{134.4}
$$
Gdy granica istnieje, dla całego ciągu
$$
 m_f(r)=2r+\frac{2r}{k\log r}\big(C_*+o(1)\big).
$$
Gdy $C_*=B_k$, w projekcie otrzymujemy zawsze $E_r\to B_k$ bez (134.1)–(134.2). Dla dodatniego $B_k=C_*$ korzystamy dodatkowo z wejść XC–XCIII i obcięcia przed deformacją. Oba brzegi omawia [CXXXVII](ALFA_CXXXVII.md).

## 1. Co mierzą warunki

Kryterium (134.4) jest tym samym kryterium co (99.7), teraz dla innej klasy. Przy $1/\Gamma<\sigma_k$ szukamy grup realizujących najmniejszy wykładnik kosztu. Przy $1/\Gamma\ge\sigma_k$ możemy dopuścić większe koszty na wybranym podciągu, do wykładnika $1/\sigma_k$ włącznie. Iloraz dotyczy położeń **logarytmicznych**, nie oryginalnych wag.

Do (134.1) wystarcza $\limsup_{U\to\infty}\log\mathcal N(U)/U\le1/s_*$ z liczbą wag z CXXX. Istotnie liczba stopni swobody jest wtedy najwyżej $\exp((1-\xi/s_*+o(1))T)$ w badanym zakresie. Wolno też pominąć w liczeniu całe grupy z kosztem ponad $e^T$, bo są kontrolowane dokładnie przez (131.5). Dla $\Gamma\sigma_k>1$ i $C_*>0$ wniosek zawiera więc (130.3) przy warunku odstępu tylko na wskazanym tam podciągu.

Dla klas XCVI z (85.1) i ograniczoną liczbą wag w grupie wystarcza w **obu** wierszach (96.2) nierówność $\tau s_*\le1$ przy $C_*>0$. Liczenie i odstępy wynikają jak w CXXX, ponieważ w XCVI szerokość ma wykładnik większy od $1/s_*$. W (134.4) bierzemy wszystkie grupy. Ta droga dopuszcza też ogólne wielomiany i dowolne znaki z (78.2) przy zachowaniu założeń o koszcie i geometrii. Dla różnic dzielonych można wziąć $d_0$ wspólne, bo dodatkowe współczynniki wobec wyboru lokalnego w LXXXV zwiększają maksimum co najwyżej o stały czynnik dla ograniczonej liczności. Wynika to z rekurencji z LXXVIII §2 przed skalowaniem, o pierwiastkach modułu $\le1$ i ograniczonym rzędzie. Zmiana kosztu o $O(1)$ nie wpływa na graniczny wykładnik.

## 2. Konieczność i podział dowodu

Z (79.1) oraz LXXVII §3 mamy $\limsup E_r\le\limsup M(r)=C_*$. Gdy już znamy równość w (134.3), istnienie granicy wymusza $M(r)\to C_*$. Dla $C_*>B_k$ wybieramy maksymalizator (77.5). Ma $u_i/\log r\to s_*$, $D_i\log r/r\to0$ przez jedyność maksimum na dopuszczalnym zakresie, jak w LXXXII §2. W szczególności dla $r=\lfloor e^{j/s_*}\rfloor$ dostajemy środki $j+o(j)$ spełniające drugi warunek w (134.4). Kolejne ścisłe rekordy dają pierwszy warunek. Nie wymaga to żadnej dolnej osłony rozstawu.

Pozostaje osiągnąć $C_*$ na pewnym ciągu, a przy (134.4) na wszystkich dużych rzędach. [CXXXV](ALFA_CXXXV.md) uwzględnia przesunięcie maksimum przy zespolonym czasie. [CXXXVI](ALFA_CXXXVI.md) dowodzi obu stwierdzeń z rozdzieleniem maksimum na brzegu kosztu i w środku zakresu. Nie wyprowadzamy stąd $E_r=M(r)+o(1)$ przy każdym oscylującym profilu, ani szybkości zbieżności.
