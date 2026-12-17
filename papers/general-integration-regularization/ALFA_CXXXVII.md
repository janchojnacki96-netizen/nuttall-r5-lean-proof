# Alfa CXXXVII · dwa przypadki z wartością brzegową

17 grudnia 2026 · [Teza](ALFA_CXXXIV.md) · [Podział przy 1/r](ALFA_XCI.md) · [Dodatni brzeg](ALFA_XCIII.md) · [Odcięcie](ALFA_CXVIII.md)

**Cel.** W klasie CXXXIV z (78.2) załóżmy $C_*=B_k$. W tej części nie nakładamy (134.1)–(134.2). Wykorzystujemy osobne wejścia z poprzednich etapów dla dwóch rodzajów brzegu. Przez (77.5), LXXVII §3 i (79.1) mamy $M(r)\to B_k$ oraz $\limsup E_r\le B_k$ w obu przypadkach.

## 1. Wartość zero

Jeśli $C_*=B_k=0$, to $\Gamma>1$, bo dla $\Gamma\le1$ dopuszczalne jest $\sigma_k$, gdzie $R_k$ jest dodatnia. Wystarcza XCIX §2. Wprawdzie ta notatka rozpatrywała dwie węższe klasy, lecz dowód (99.5) używa tylko (78.4), wykładniczej osłony na $N_n$ z (78.2), wzrostu z XXXV i $\Gamma>1$. Dla $1<\gamma<\gamma'<\Gamma$ mamy ostatecznie $D_n\ge e^{\gamma' u_n}$ oraz $N_n(1+\log(N_n+1)+u_n^2)=o(e^{\gamma' u_n})$. W połowie ubytku mieści się sumowanie według XXXV. Daje to całkowitość (99.3). Obrót zmiennej z XCIX §2 daje (35.2), również gdy $\Gamma=\infty$. Stosujemy LXXXI §4 przy $M(r)\to0$, z wejściami XXXIII–XXXIV dla pierwszej niecałkowitej potęgi. Otrzymujemy $\liminf E_r\ge0$.

## 2. Dodatnia wartość i bardzo drogie grupy

Przy $C_*=B_k>0$ mamy $k<1-2/\pi$ i $\Gamma=\infty$ przez ścisły wzrost (77.3) na początku. Do dolnego oszacowania weźmy $0<4\eta<B_k$,
$$
 q=\lfloor r+(B_k-3\eta)r/(k\log r)\rfloor,\qquad T=\log q .
$$
Istnieje $U_q\to\infty$, $U_q=o(T)$ takie, że
$$
 u_i>U_q\quad\Longrightarrow\quad D_i\ge q^3 .\tag{137.1}
$$
Na przykład można wziąć maksimum z $\sqrt T$ i wszystkich $u_i$ o $D_i<q^3$. Zbiór jest skończony, a na każdym ciągu z $u_i\ge cT$ przy ustalonym $c>0$ definicja $\Gamma=\infty$ wyklucza taki koszt od pewnego miejsca.

W (36.1) pozostawiamy pierwszą wagę i wszystkie grupy do $U_q$. Resztę szacujemy na dodatniej osi przed deformacją dla czasów z XCII, które dążą do zera, i $kL(1-p/q)\to B_k>0$. To ta sama normalizacja co w CXVIII §1. Dla $Y=\exp(L(\theta+(1-\theta)x)^k)$, $x\ge0$, rozróżniamy dwa zakresy.

- Przy $A_iY\le q^{3/2}$ mamy $u_i\le(3/2)T+O(1)$ i $N_i\le q^{3/4+o(1)}$. Przez (78.4) i (137.1) logarytm modułu całej grupy jest $\le-q^3+O(q^{3/2})+o(q^2)\le-q^3/2$. Liczba takich grup jest wielomianowa.
- Przy $A_iY> q^{3/2}$ wracamy do oryginalnych wag. Co najmniej połowa zaniku pozostaje po zsumowaniu według XXXV. Dla $Y>q^2$ można zachować dodatkowo czynnik $e^{-cY}$ z mniejszą stałą w pierwszym zaniku.

Dla $Y\le q^2$ mamy $x=O(1)$. Na wyjściowej drodze $K+\varepsilon^5$ z pionami płacimy $\exp(O(q))$ i całkowalną osłonę z (36.4), bo $q(1-p/q)\asymp q/T$. Dla $Y>q^2$ działa $x=O((1+\log Y)^{1/k})$ i $q(1+\log Y)^{1/k}=o(Y)$ jednostajnie. Daje to błąd $O(\exp(-c q^{3/2}))$ w wariacji, z tymi samymi osłonami jądra co w CXVIII §1. Nie przenosimy ogona na drogę przeznaczoną dla pierwszej wagi.

## 3. Znak sumy zatrzymanej z błędem

Na zatrzymanej liście mamy $q^{o(1)}$ pojedynczych wag przez XXXV i $U_q=o(T)$. Dzielimy tę listę od nowa przy odstępie $1/r$ zgodnie z XCI. Nie jest konieczne porównanie nowych kosztów ze starymi. Każda nowa grupa ma $u_i/T=o(1)$, a jej koszt jest nieujemny. Każda ustalona dalsza waga jest od pewnego miejsca obecna osobno, bo $U_q\to\infty$ i odstępy od jej dwóch sąsiadów są ustalone.

Wszystkie grupy są więc pierwszego rodzaju z XCII §1. W (89.3) na małym przedziale czasów z XCII próg maksymalny zbiega do $B_k$. Od góry wynika to z nieujemności kosztu, rozwinięcia przy zerze i odrzucenia dużych kosztów z LXXXIX §2. Od dołu wystarcza dowolna ustalona dalsza waga o stałym koszcie. Ponadto zwycięzca ma $u_i\to\infty$ przez porównanie z następną ustaloną wagą z XCIII §2. Te fakty zastępują argument o profilu z XCIII. W XC §1 lista mieści się w całości w części początkowej dla każdej ustalonej małej $\rho>0$, współczynniki i liczności mają osłony z XXXV. Pozostaje jedna i ta sama macierz odniesienia z pierwszej wagi, z interpolacją. Nie wymaga się (35.2) ani dodatniości każdej obciętej sumy dla zastosowania samej tożsamości macierzowej i osłon na drogach.

Wybór czasu i amplitudy XCII oraz XCIII §§3–4 daje dla pewnego całkowitego $p\le r$, $m=2q$ dwa znaki ilorazu z zapasem rzędu co najmniej $1/T^2$. Do reszty w tym samym rozwinięciu dokładamy pominięty ogon z §2. Jego wariacja jest mniejsza od każdej potęgi $q^{-1}$ i pochłania czynniki wielomianowe z (23.3) na przesunięciu $\varepsilon^5$. Dokładniej na lokalnych odcinkach w końcowym porównaniu XCIII wariacja jest ograniczona, a jądro kosztuje potęgę $T$. Przy jednym lub większej liczbie punktów ogona stosujemy osłonę Hadamarda z CXXVI §1. Nawet przy czynniku $(C T^D)^j$ w każdym wyrazie suma kosztuje najwyżej $\exp(O(T^{2D}))$ razy wariacja ogona z potęgą $T$. Wynika to z $j^{j/2}/j!\le e^j/\sqrt{j!}$ i Cauchy'ego–Schwarza z wagą $2^{-j}$. Błąd pozostaje $o(T^{-2})$. W szczególności oba znaki dotyczą pełnej funkcji. Jak w XCIII otrzymujemy $m_f(r)>2q$ i po $\eta\downarrow0$ granicę dolną $B_k$.

**Status.** Łącznie z [CXXXVI](ALFA_CXXXVI.md) daje to projekt klasyfikacji z CXXXIV. Dodatni przypadek brzegowy zależy w szczególności od drogi w XC, wyboru w XCII i błędu w (93.4). Kontrola (137.1) i zaniku na osi nie zastępuje tych przesłanek. Nie jest tu wyznaczony drugi wyraz przy $C_*=0$.
