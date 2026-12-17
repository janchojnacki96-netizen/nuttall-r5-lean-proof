# Alfa LXXIII · porównanie minimów dwóch pojedynczych wag

17 grudnia 2026 · [Punkty 1 i 7](STATUS.md#kolejnosc) · [Rozkład faz](ALFA_LXXII.md) · [Amplituda](ALFA_LXIX.md) · [Test porównania](check_alfa_lxx_lxxii.py)

**Projekt twierdzenia porównawczego.** Zakładamy wnioski LXV oraz LXIX–LXXII. Porównujemy dwie funkcje z XL.1 z tą samą potęgą całkowitą $k\ge2$ i tym samym $a_1$. Dla przejrzystości piszemy
$$
 f_j(t)=e^{c_jt^k}P_j(e^{b_jt^k})\exp(-a_1e^{b_jt^k}),
 \qquad \nu_j=c_j/b_j+\deg P_j,\qquad \Delta=\nu_2-\nu_1.
$$
Tu $b_j>0$, oba wielomiany są dodatnie na $[1,\infty)$. Indeks $j$ oznacza wybór funkcji. Każdą funkcję badamy oddzielnie. W szczególności nie wnioskujemy stąd o minimum sumy $f_1+f_2$.

## 1. Przesunięcie progu

Dodatnia zmiana skali argumentu nie zmienia minimum. Dla $a>0$ mamy $I^m[f(a\,\cdot)](t)=a^{-m}(I^mf)(at)$, co daje równoważność znaków w obu kierunkach. Możemy przyjąć $b_1=b_2=1$ po zmianie $c_j$ na $c_j/b_j$. Na tym etapie nie ma asymptotyki.

Wspólne $a_1,k$ oznaczają te same $L,\varepsilon,h$ przy tym samym $r,q$ i zerowym czasie. Potencjał, końce, działanie $F_*$ i położenie siodła są identyczne. Przy $q=q_{0,1}$, czyli pierwszym progu, oznaczmy przez $B,\ell_0$ wielkości z (65.2) i (70.4). Z (69.5) mamy
$$
 \log|D_{*,2}/D_{*,1}|=\Delta\log(8\cos^2(\phi/2)/h)+o(1)
 =\Delta\ell_0+o(1),\qquad
 \arg(D_{*,2}/D_{*,1})=(\pi-\phi)\Delta+o(1)\pmod{2\pi}.
$$
W ostatnim porównaniu modułów korzystamy z (65.4) i $hB/\varepsilon\to H_k$. Przy przesunięciu $m=2q$ o ograniczone $x$ pochodna drugiego logarytmu amplitudy $\mathcal L_{*,2}$ względem $m$ wynosi $-\ell_0+o(1)$ jednostajnie, dokładnie jak w (70.4). W punktach $x=\Delta\pm1$ mamy przeciwne znaki, zatem jedyny lokalny próg drugiej wagi leży między nimi. Wstawiając jego wartość do rozwinięcia, otrzymujemy
$$
 m_{0,2}-m_{0,1}=\Delta+o(1/B),\qquad
 \tau_{r,2}-\tau_{r,1}=\pi\Delta+o(1)\pmod{2\pi}
 \quad\text{(druga relacja dla parzystego }k\text{)} .
\tag{73.1}
$$
Dla fazy wykorzystaliśmy także osłonę $O(\varepsilon)$ przy zmianie $m$ o $O(1)$ z LXXII §2. Bez uwzględnienia zespolonego współczynnika amplitudy drugi wzór nie wynika z porównania samych progów.

## 2. Częstości różnic całkowitych

Piszmy $n=\lfloor\Delta\rfloor$, $\gamma=\Delta-n$, $d=\operatorname{dist}(\Delta,2\mathbb Z)\le1$. Przy wyborze $r$ jednostajnie spośród $1,\ldots,N$ mamy przy $N\to\infty$
$$
 m_{f_2}(r)-m_{f_1}(r)\ \Longrightarrow\
 n+X+\mathbf 1_{\{k\text{ parzyste}\}}Y ,
\tag{73.2}
$$
gdzie $X,Y$ są niezależne, $X$ przyjmuje 1 z prawdopodobieństwem $\gamma$ i 0 z prawdopodobieństwem $1-\gamma$, zaś
$$
 \Pr(Y=1)=\Pr(Y=-1)=d/2,\qquad \Pr(Y=0)=1-d.
$$

Istotnie reguły (72.1) wolno zastosować jednocześnie do obu wag po pominięciu zbioru gęstości zero. Z (73.1) różnica sufitów to $n$ plus wskaźnik $\{m_{0,1}\}>1-\gamma$, poza pasami o malejącej szerokości przy punktach skoku. Gdy $k$ jest parzyste, drugą poprawką jest różnica wskaźników
$$
 \mathbf 1_{\{(-1)^r\cos y>0\}}-
 \mathbf 1_{\{(-1)^r\cos(y+\pi\Delta)>0\}},\qquad y=\tau_{r,1}.
$$
Dwa półokręgi są przesunięte o krótszy kąt $\pi d$. Każda z dwóch części rozłącznych ma długość $\pi d$. Z (72.4) na każdej parzystości zmienne $X$ i $Y$ korzystają z niezależnych jednostajnych współrzędnych torusa. Brzegi mają miarę zero, więc błędy z (73.1) nie zmieniają częstości. Dla nieparzystego $k$ wystarcza sam rozkład pierwszej współrzędnej.

Różnice są ograniczone przez (65.3) i (73.1), zatem również ich średnia zbiega do $\Delta$, a wariancja do $\gamma(1-\gamma)+\mathbf 1_{\{k\text{ parzyste}\}}d$.

## 3. Przykłady i ograniczenia

- Dla $\Delta=0$ oba minima są równe na zbiorze rzędów gęstości 1, także gdy niższe współczynniki wielomianów są różne.
- Dla $f_1(t)=\exp(-e^{t^k})$ i $f_2(t)=e^{t^k}f_1(t)$ mamy $\Delta=1$. Dla potęgi nieparzystej drugie minimum jest większe o 1 na zbiorze gęstości 1. Dla parzystej przewidywane różnice 0 i 2 mają częstość po $1/2$. W tym ostatnim przypadku $m_{f_2}(r)=m_{f_1}(r+1)$ na zbiorze gęstości 1 przez (72.1), (72.3) i odwrócenie znaku cosinusa.
- Dla $\Delta=2$ różnica 2 ma częstość 1 przy obu parzystościach $k$.

To porównanie dotyczy ustalonych parametrów i asymptotycznych częstości. Nie rozstrzyga wszystkich wyjątkowych rzędów. Zmiana $a_1$ zmienia już samo równanie dla $L$. Przeniesienie powyższego prawa na różne $a_1$, sumy theta albo rozmiary rosnące wraz z parametrami wymaga osobnego argumentu.
