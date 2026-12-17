# Alfa CLXVII · pełna druga poprawka dla izolowanej wagi

17 grudnia 2026 · B · [Dwa siodła](ALFA_CLXVI.md) · [Pion rzeczywisty](ALFA_CLXV.md) · [Test](check_alfa_clvi.py)

**Projekt twierdzenia.** Dla szeregu i podciągów z CLXV przy każdej ustalonej $0<\lambda<\infty$ mamy
$$
 \boxed{E_{r_i}=J(r_i)+\frac{\max(0,\Psi(\lambda))}{W^2}
                      +o(W^{-2}).}\tag{167.1}
$$
Tutaj $\lambda=\lim (1-u_i/T)^{1/k}/s_J^2$, $s_J=1-r_i/q_J$, $q_J=X_f(r_i)/2$, $T=\log r_i$, $W=\log T$ oraz $\Psi$ jest z CLXIII. Nie zakładamy szybkości zbieżności do $\lambda$. W (165.2) obie granice są zatem równe górnemu końcowi. Wynik wymaga niezależnej kontroli osłon CXIX oraz nowych przejść na drogi zależne od skali.

## 1. Przejście przez prostą ujemną

Pozostaje $\lambda>1/2$. Wybieramy $\Psi(1/2)<h<\Psi(\lambda)$ i poziomy z CLXIV. Niech $\mu_0\in(1/2,\lambda)$ będzie jedynym rozwiązaniem $\Psi(\mu_0)=h$ i $z_0=\lambda-\mu_0$. Pracujemy na małym stałym otoczeniu $z_0$ zawartym w $(0,\lambda-1/2)$. Jak w CLXV §2 skok, wcześniejsze i późniejsze składniki poza odniesieniem mają wariację mniejszą od każdej potęgi $q^{-1}$.

Dla $w_*=v_*/b$ z CLXVI ustawiamy $Z(z)=K_*(w_*,w_*)m_+$ z (20.3) i (166.3). Z modelu $K_*(w_*,w_*)=-(1+o(1))/w_*^2$ przez wzór na $ig'$ i rozwinięcie $\mathcal D$ przy nieskończoności jak w (36.9). Rozwinięcie jest jednostajne na badanym sektorze. Logarytm modułu prefaktora w $Z$ kosztuje $O(T)$. Z (166.2)–(166.3) mamy
$$
 N^{-1}\log|Z(z)|=2(\Psi(\lambda-z)-h)+o(1).
$$
Przez ciągłość wybieramy $z_i\to z_0$ z $|Z(z_i)|=1$. Dla każdego ustalonego $A>0$ jednostajnie przy $0\le y\le A$,
$$
 Z(z_i-y/N)=Z(z_i)\exp(yv_+(\mu_0))(1+o(1)).\tag{167.2}
$$
To wynika z pochodnej dokładnej fazy w (166.2). Iloraz prefaktorów dąży do 1, bo po wyjęciu potęg $D,b,q,N,\varepsilon$ pozostałe czynniki mają ciągłe niezerowe granice jednostajnie na otoczeniu. W szczególności w hesjanie $e^g((g')^2+g'')/D\to v_+ k\lambda^{k-1}$ przez (166.1). Do tej zmiany czasu nie używamy pochodnej błędu całkowania Gaussa.

Wybieramy $A>2\pi/\Im v_+(\mu_0)$. Główny wyraz po prawej (167.2) dla dwóch dopuszczalnych $y$ jest kolejno dodatni i ujemny rzeczywisty. Oba moduły są co najmniej 1 i najwyżej $\exp(A\Re v_+(\mu_0))$. Ta stała może rosnąć przy $\mu_0\downarrow1/2$. Granicę po rzędach bierzemy przy ustalonym $h$.

## 2. Iloraz wyznaczników

Przy tych dwóch czasach $|m_+|=O(b^{-2})$. Okna mają promień $O(N^{-2/5}/b)$ w $w$, a błąd poza nimi jest mniejszy od każdej potęgi $q^{-1}$. W CI §3 wstawiamy ten promień i dowolną stałą osłonę $|Z|$ zamiast 2. Szereg geometryczny nadal zbiega, bo promień razy dowolna stała potęga $T$ dąży do zera. Z (101.3)
$$
 \frac{\det M}{\det M^\circ}=1+2\Re Z+(1-\beta^2)|Z|^2+o(1).
$$
Odległości $d_\pm$ od obu końców łuku są równoważne $|w_*|$, więc $\beta\to1$. Ilorazy mają przeciwne znaki z zapasem. Oba czasy dotyczą tych samych całkowitych $p,2q$. Zatem jak w CLXV mamy $\liminf W^2(E_r-J)\ge h$. Pozwalamy $h\uparrow\Psi(\lambda)$ i stosujemy (163.1) z ciągłością. To dowodzi (167.1).

**Co zmienia ten wzór.** W przykładzie CLVIII przy $\lambda_0<\lambda<1/2$ pełny profil zawyża wynik o
$$
 \frac{L_\lambda-\max(0,\Psi(\lambda))+o(1)}{W^2}.
$$
Przy $\lambda\ge1/2$ współczynniki w tej skali są równe. Nie wynika stąd zgodność do błędu $O(W/T)$. Przy $\lambda<c_{\rm v}$ działa silniejsze dokładne zaokrąglenie CLVII. Wzór nie obejmuje konkurencji kilku równie silnych wag w warstwie ani $\lambda\to\infty$.
