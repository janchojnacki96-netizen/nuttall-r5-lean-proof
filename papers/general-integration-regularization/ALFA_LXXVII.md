# Alfa LXXVII · koszt przy ustalonej wadze i maksimum z ograniczeniem

17 grudnia 2026 · [Punkty 2, 4 i 5](STATUS.md#kolejnosc) · [Próg w parach](ALFA_LXXVI.md) · [Testy](check_alfa_lxxvii_lxxx.py)

**Cel.** Dla $0<k<1/2$ ustalonego badamy
$$
 E_r=\frac{k\log r}{2r}\big(m_f(r)-2r\big).
$$
W [LXXVI](ALFA_LXXVI.md) znak minus powodował ścisłą stratę przy $\gamma\sigma_k>1$. Poniżej wyznaczamy maksimum w zadaniu skalarnym. Przeniesienie na $E_r$ jest osobnym projektem w [LXXVIII](ALFA_LXXVIII.md)–[LXXXII](ALFA_LXXXII.md). [LXXXIII](ALFA_LXXXIII.md) podaje wynik dla rodziny (76.1).

## 1. Którą zmienną należy utrzymać

Niech $P=\pi/2$, $d=1-k$, $h=1-\theta$, $0<\sigma<1$, $Z=(1-\sigma)^{1/k}$, $0\le\theta<Z$. W równaniu (52.4) $\sigma$ oznacza $u_j/L$, $u_j=\log(a_j/a_1)$. Przy ustalonym $\sigma$ definiujemy
$$
 y=\frac{1-Z}h=\tanh v,\quad X=1-y,\quad
 l=\cosh v,\quad\alpha=\arccos y,\qquad
 G(\sigma,C,\theta)=l(\alpha-PZ^d)/h-vC .
\tag{77.1}
$$
Jest to graniczna wartość $(kL/2)\Re F_*$ z (52.6). Symbol $G$ dotyczy tu wyłącznie funkcji rzeczywistej, funkcję zespoloną z (36.2) zachowujemy w tamtej notacji. Dla kosztu $b\ge0$ próg równania $G=b$ to
$$
 B(\sigma,b,\theta)=\frac{l(\alpha-PZ^d)}{hv}-\frac b v.
$$
Nie wystarcza porównać $R(v,\theta)$ przy stałym $v$. Po zmianie czasu zarówno $v$, jak i mnożnik kosztu $b$ ulegają zmianie.

**Lemat.** Dla $C\ge0$ zachodzi $G_\theta<0$ przy stałym $\sigma,C$. Rzeczywiście $v_\theta=l^2 y/h$ i
$$
 G_\theta=\frac{l^2}{h^2}\left[l(\alpha-PZ^d)-y(1+hC)\right].
\tag{77.2}
$$
Z $Z^d\ge Z\ge1-y$ mamy $\alpha-PZ^d\le Py-\arcsin y$. Funkcja $Py-\arcsin y-y\sqrt{1-y^2}$ znika na obu końcach $[0,1]$ i ma pochodną $P-2\sqrt{1-y^2}$, która raz zmienia znak z minusa na plus. Daje to ścisłą nierówność w środku. W szczególności żaden późniejszy czas nie podnosi dodatniego progu ponad wartość w zerze, także przy $b>0$. Na zwartych podzbiorach dziedziny mamy jednostajny zapas w (77.2).

## 2. Funkcja jednej zmiennej

Piszmy $R_k(\sigma)=B(\sigma,0,0)$ i $v_\sigma=\operatorname{arctanh}(1-(1-\sigma)^{1/k})$. Z (52.2)
$$
 R_k(\sigma)=\frac{\cosh v_\sigma}{v_\sigma}
 \big[\arccos(\tanh v_\sigma)-P(1-\sigma)^{d/k}\big],\qquad
 R_k(0)=Pd-1,\qquad R_k(1)=0 .
\tag{77.3}
$$
Wartości brzegowe są granicami. Z [LX](ALFA_LX.md) i ścisłego wzrostu $v_\sigma$ mamy ścisły wzrost $R_k$ do $\sigma_k$, potem ścisły spadek do zera. Oznaczmy $B_k=\max(0,Pd-1)$. Dla $0<s\le1$
$$
 \mathcal M_k(s)=\max\left(0,\max_{0\le\sigma\le s}R_k(\sigma)\right)
 =\max(0,R_k(\min(s,\sigma_k))).
\tag{77.4}
$$
Przy $s=0$ używamy $B_k$. Dla $k>k_c=1-2/\pi$ istnieje dokładnie jedno $\sigma_z\in(0,\sigma_k)$ z $R_k(\sigma_z)=0$. Wtedy $\mathcal M_k(s)=0$ dla $s\le\sigma_z$. Przy $k\le k_c$ i $s>0$ mamy $\mathcal M_k(s)>B_k$.

## 3. Profile zależne od rzędu

Dla rosnących środków $u_n>0$ dążących do nieskończoności i kosztów $D_n\ge0$ definiujemy dla rzeczywistych $r>1$
$$
 \sigma_{n,r}=u_n/\log r,\qquad b_{n,r}=k(\log r)D_n/(2r),\qquad
 M(r)=\max\left(\{B_k\}\cup
 \left\{R_k(\sigma_{n,r})-\frac{b_{n,r}}{v_{\sigma_{n,r}}}:0<u_n<\log r\right\}\right).
\tag{77.5}
$$
W każdym rzędzie wystarcza skończona liczba składników. Poziom $B_k$ zabezpiecza dwa końce przedziału. Jego obecność we wzorze nie dowodzi automatycznie dolnego oszacowania dla wyznaczników.

Mamy $B_k\le M(r)\le\mathcal C(k)$ i $M(q)-M(r)=o(1)$ dla $q/r\to1$. Istotnie każdy kandydat przekraczający $B_k+\eta$ z ustalonym $\eta>0$ ma $\sigma$ w zwartym podprzedziale $(0,1)$, $b$ ograniczone. Dla tych samych indeksów obie zmienne zmieniają się jednostajnie o $o(1)$. Stosujemy porównanie w obie strony i zmniejszamy $\eta$.

**Kryterium pełnej stałej.** Zachodzi $M(r)\to\mathcal C(k)$ dokładnie wtedy, gdy dla każdego dużego $r$ da się wybrać $n=n(r)$ z
$$
 \frac{u_n}{\log r}\longrightarrow\sigma_k,\qquad
 \frac{D_n\log r}{r}\longrightarrow0 .
\tag{77.6}
$$
Wynika to z jedyności maksimum i nieujemności odejmowanego kosztu. Ta sama równoważność działa na podciągach. W przeciwieństwie do samego warunku ilorazów w LXII wyrażenie (77.6) widzi koszt zaniku współczynnika po połączeniu grupy.

Jeżeli $u_{n+1}/u_n\to1$ oraz $\log(1+D_n)/u_n\to\gamma\in[0,\infty]$, to
$$
 M(r)\longrightarrow \mathcal M_k(\min(1,1/\gamma))
\tag{77.7}
$$
z $1/0=+\infty$, $1/\infty=0$. Dla dowolnego $0<\sigma<\min(1,1/\gamma)$ wybieramy ostatni środek poniżej $\sigma\log r$. Wówczas $b_{n,r}\to0$. Przy granicy $\sigma>1/\gamma$ koszt dąży do nieskończoności. Zwartość dla kandydatów powyżej $B_k+\eta$ i ciągłość przy dochodzeniu z lewej kończą dowód, również w przypadku równości $\gamma\sigma_k=1$. Dla samego $\limsup M(r)$ wystarczy wziąć $\gamma=\liminf_n\log(1+D_n)/u_n$ bez warunku ilorazów. Do dolnej granicy bierzemy podciąg realizujący ten liminf i $r=\lfloor\exp(u_n/\sigma)\rfloor$ dla każdego takiego $\sigma$.

**Następny krok.** [LXXVIII](ALFA_LXXVIII.md) definiuje $D_n$ z danych rzeczywistego szeregu. [LXXXI](ALFA_LXXXI.md) rozstrzyga, kiedy $E_r=M(r)+o(1)$.
