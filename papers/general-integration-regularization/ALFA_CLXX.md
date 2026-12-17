# Alfa CLXX · sumowanie zespolonych siodeł bez odstępów

17 grudnia 2026 · B · [Lemat o łuku](ALFA_CLXIX.md) · [Dwie masy](ALFA_CLXVII.md) · [Większa skala](ALFA_CLXXIII.md)

**Projekt.** W CLXVIII przy $\lambda>1/2$ można skreślić (168.1). Podajemy argument również dla drugiego skalowania, w którym zanika część rzeczywista pochodnej. Nadal używamy (101.2). Wszystkie stałe w symbolu $O_{\log}$ oznaczają dowolną ustaloną potęgę $T=\log r$.

## 1. Dane do sumowania

Niech $\rho$ będzie skalą $b$ z CLXVI albo $c$ z CLXXII, $N=q\rho$, $q\sim r$, $w=v/\rho$, $\theta=z\rho^2$. Pracujemy na ustalonym małym przedziale parametru $h$ wybierającego $q$, z $p$ największym parzystym $\le r$. Położenia $\ell_j=Z_j/\rho^2$ są stałe przy zmianie $h,z$. Piszemy $\ell_0=\max_j\ell_j$. Wystarczy następujący zestaw danych dla wag z $\ell_0-\delta\le\ell_j\le\ell_0$ przy małym stałym $\delta>0$.

1. Górna masa ma model (166.3) ze skalą $\rho$, dokładnym działaniem $S(\ell,z,h)$ w siodle i argumentem $w_*=v_*/\rho$. Dolna jest sprzężona. Błąd całki oraz wariacja na oknie promienia $O_{\log}(N^{-2/5})$ są odpowiednio $O_{\log}(N^{-1/5})$ i $O_{\log}(1)$ razy moduł modelu. Poza oknem jest strata szybsza od każdej potęgi $r^{-1}$ względem modelu. Cała reszta spoza rozważanej rodziny ma taki sam zanik bezwzględny.
2. Niech $\mathcal Z=K_*(w_*,w_*)m_+=A\exp(NS)$. Mamy $|\log|A||=O(T)$, $|K_*(w_*,w_*)|\asymp\rho^2$, $1/\rho=O_{\log}(1)$. Na karcie pochodne do rzędu dwa $S,v_*$ i pierwsze logarytmiczne pochodne $A$ po $\ell,z$ są $O_{\log}(1)$. Dalej $\Re S_\ell,-\Re S_z\ge T^{-B}$ dla pewnego $B>0$. Przy $\ell_0$ istnieje wewnętrzny pierwiastek $z_*(h)$ równania $\Re S=0$. Wzdłuż niego $-S_z$ zbiega jednostajnie do ciągłej funkcji $V$ o dodatniej części urojonej i nieujemnej rzeczywistej.
3. Na tym pierwiastku $w_r(h)=(q/r)S_\ell(\ell_0,z_*(h),h)$ ma granicę w $C^1$ o niestałej części urojonej. Zaokrąglenie $q$ kosztuje $O_{\log}(1/r)$ w $h$. Liczba wag jest $r^{o(1)}$.

## 2. Najpierw poziom, potem czas

W (169.1) używamy $t_j=r\rho(\ell_0-\ell_j)$. Otrzymujemy **całkowite** $q$ oraz $P=P(w_r(h))$ z $|P|\ge r^{-o(1)}$. Ponownie bierzemy dokładny pierwiastek dla tego poziomu. W przedziale $|z-z_*(h)|\le T^{B+2}/N$ dla $t_j\le T^{B+4}$ mamy
$$
 N(S_j-S_0)=-t_j w_r(h)+O_{\log}(1/r),\qquad
 A_j/A_0=1+O_{\log}(1/r),\qquad
 w_{*,j}-w_{*,0}=O_{\log}(1/r).
$$
To Taylor po $\ell$, z zamrożeniem pochodnej w pierwiastku. Dla większych $t_j$ w tej rodzinie moduł stosunku wykładników jest $\le\exp(-T^4/2)$ przez całkowanie $\Re S_\ell$. Także ich wkład do $P$ znika z tym zapasem. Stąd
$$
 \sum_j\mathcal Z_j(z)=\mathcal Z_0(z)(P+O(r^{-1+o(1)})).
$$
Na końcach przedziału $N\Re S_0$ przekracza odpowiednio $T^2$ lub spada poniżej $-T^2$ w sensie nierówności słabych. Zatem istnieje $z_r$ z $|\mathcal Z_0(z_r)P|=1$, w odległości $O(T^{B+1}/N)$ od środka. W nim i przy $z=z_r-y/N$, $0\le y\le Y$ dla ustalonego $Y$, mamy
$$
 \mathcal Z_0(z)P=\mathcal Z_0(z_r)P\exp(yV(h))(1+o(1)).
$$
W tych czasach suma **modułów** modeli i całkowita wariacja są $r^{o(1)}$. Nie trzeba ich ograniczać stałą. Suma modeli z błędami Gaussa, z przekątną w środku, to $\mathcal Z_0(z)P+o(1)$.

## 3. Dwa małe okna

Wszystkie istotne okna mieszczą się w dwóch dyskach promienia $r^{-2/5+o(1)}$ w zmiennej $w$. W stopniach 1 i 2 zamiana jądra na wartości $K_*$ w środkach kosztuje $r^{-1/5+o(1)}$ przez (101.2). Po zamianie grupujemy całki przed przejściem granicznym. W stopniu $n\ge3$ odejmujemy w każdym dysku pierwszy z jego wierszy od pozostałych. Dla $a$ punktów z dysków, $n-a$ z reszty, osłona po scałkowaniu wynosi najwyżej
$$
 \frac{n^{n/2}2^n}{n!}\,r^{o(1)n}
 (r^{-2/5})^{(a-2)_+}(r^{-3})^{n-a}.
$$
Tu $o(1)$ jest wspólne dla wszystkich $n$, przez osłony wpisów i pierwszych pochodnych. Daje to sumę $o(1)$, także z zewnętrznymi punktami stopni 1 i 2. Z (101.3) przy $|w_{*,0}|\to\infty$ współczynnik kwadratowy $1-\beta^2=o(1)$ mnoży już **ograniczony** kwadrat modułu sumy. W rezultacie
$$
 \det M/\det M^\circ=1+2\Re(\mathcal Z_0(z)P)+o(1).\tag{170.1}
$$
Przy $Y>2\pi/\inf\Im V$ wybieramy kolejno argument 0 i $\pi$ głównego wyrazu zespolonego. Oba moduły są co najmniej $1-o(1)$. Otrzymujemy przeciwne znaki przy tym samym $p,2q$ jak w CLXVII.

## 4. Sprawdzenie dla $\lambda>1/2$ skończonego

Wybieramy krótki ustalony odcinek $\Psi(1/2)<h<\Psi(\lambda)$ dowolnie blisko prawego końca. Stosujemy CLXVI przy $\rho=b$ i $\ell_0=\lambda_r$. Z (166.1) i (164.1) zbieżność jest też w $C^1$ po $h,\ell,z$. Istotnie $s/b=1+h/W+o(1/W)$ z pochodną $1/W+o(1/W)$, a reszty (36.3) są analityczne po parametrach. Stąd $z_*(h)\to\lambda-\Psi^{-1}(h)$ w $C^1$, $-S_z\to v_+(\ell-z)$ i przez stacjonarność
$$
 S_\ell=T b^{2k} k\ell^{k-1}v_*/g'(X_*)\to v_+(\ell-z).
$$
Ta ostatnia granica ma również jedną pochodną przez (166.1). Funkcja $\sqrt{2\mu-1}/\mu$ nie jest stała na żadnym przedziale $\mu>1/2$. Osłony pochodnych prefaktora wynikają z (166.3), niezerowej granicy $\det H_*/(Tb^{2k})$ i rozwinięcia (20.3) przy nieskończoności. Błąd względny podany w §1 wynika z reszty sześciennej CLXVI §3 i oszacowania całki z modułu. Dla dalszych wag stosujemy CLXVIII §1 na mniejszym przedziale $h$. To sprawdza wszystkie dane. Pozwalając temu przedziałowi zbliżać się do $\Psi(\lambda)$ po przejściu granicznym dostajemy (168.2) bez (168.1).
