# Alfa CCXIV · rozproszone wagi i silnie skupione grupy powyżej granicy liczności

17 grudnia 2026 · [A6](ARCHIWUM_A.md) · [Ograniczenie metody](ALFA_CCV.md) · [Ruch maksimum](ALFA_CXXXVI.md)

**Projekt zastosowania.** Dla $0<k<1/2$ i XXXV z $P_j$ stałymi zachowujemy wejścia analityczne LXXIX, CXXXV–CXXXVI i CLXXVII. Przyjmujemy $a_1=1$, $P_1=1$. Podajemy dwie klasy, dla których projekt daje
$$
 E_r=\mathcal C(k)+o(1),\qquad \mathcal C(k)=R_k(\sigma_k).\tag{214.1}
$$
Pierwsza klasa wynika też z CXXXIV. W drugiej zastępujemy projekcję dowolnych danych z CCV przybliżeniem na jednej wybranej grupie. Górna osłona w obu klasach to surowa osłona LXXIX z kosztem zero dla pojedynczych wag. Liczność wielomianowa w $a$ jest wystarczająca do tego sumowania przez XXXV.

## 1. Rozproszone wagi

Niech $a_j=j^\delta$, $\sigma_k\le\delta<1$, $P_j=1$. Warunek (176.1) zawodzi na przedziałach sięgających powyżej $\delta$ jak w CCV §4. Do dolnej granicy potrzebujemy jednak tylko karty wokół zwycięzcy w **dodatnim** czasie. Z (60.3) przy małym stałym $\theta_b>0$ mamy $\sigma(\theta_b)<\sigma_k$ i próg dowolnie bliski $\mathcal C(k)$. Ustalamy kartę z prawym końcem $d<\sigma_k$, a dopiero później zmniejszamy perturbację poziomu z CXXXVI §2. Wtedy na całej karcie liczność wynosi $O(q^{d/\delta})=o(q/(\log q)^2)$, a odstęp kolejnych logarytmów ma dolną osłonę $c q^{-d/\delta}$. Każdy punkt karty jest granicą położeń przy koszcie zero. Działają CXXXVI §§2–4 z surowym zapasem poza kartą. Dotyczy to także $\delta=\sigma_k$. W samym czasie zero nie byłoby tego zapasu liczności.

## 2. Skupiska z dowolnym wykładnikiem liczności

Dla każdego dostatecznie dużego całkowitego $n$ dobieramy skończenie wiele różnych wag
$$
 n\le u_{nj}=\log a_{nj}\le n+e^{-n^{1+\epsilon}},
 \qquad 1\le N_n\le e^{K n},\qquad
 |P_{nj}|\le e^{K n},\qquad
 \left|\sum_j P_{nj}\right|\ge e^{-K n},\tag{214.2}
$$
ze stałymi $\epsilon>0$, $K>0$. Zakładamy dodatniość całej funkcji. Inne wagi poza tymi grupami i pierwszą mogą stanowić dowolny skończony początek przy zachowaniu XXXV. W szczególności wolno wziąć $N_n=\lceil e^{n/\delta}\rceil$ i współczynniki 1 dla **każdego** $0<\delta<1$, po dobraniu $K$. Wtedy $\log n(X)/\log X\to1/\delta$, gdzie $n(X)$ oznacza liczność z (207.1). Jeśli $\delta<\sigma_k$, już w małej karcie maksimum pojawiają się liczności większe niż $q$.

Na karcie CXXXVI §2 piszemy $T=\log q$, $R=q/T$, $x=u/T$, $y_n=n/T$. Zostawiamy całe grupy, wybierając je według $y_n$ na ustalonym małym przedziale $[a,d]\Subset(0,1)$, $a>0$. Ewentualna zmiana przy brzegu nie ma znaczenia przez stałą stratę. Po ustaleniu małego obniżenia progu niech $x_0$ będzie punktem z CXXXVI §2, a $n_*$ indeksem najbliższego $y_n$. Piszemy $y_*=y_{n_*}$. W szczególności $|y_*-x_0|\le1/T$. Dla stałego $C$ dostatecznie dużego mamy na dyskach $|x-y_n|\le 1/(4T^2)$
$$
 |\widetilde W(x)|\le e^{CR},\qquad
 \widetilde W(x)=W(x,0)e^{-\mathcal P(x_0,0)} ,
$$
a na dysku przy $*$ również $|1/\widetilde W|\le e^{o(R)}$. Są to osłony lokalne CXXXI i (79.2) z CLXXVII, bo na osi zmiana części rzeczywistej działania w odległości $1/T$ jest $O(R/T)$, na dysku zmiana kosztuje $O(q/T^2)$. Czynnik po wyjęciu działania i odwrotność kosztują $e^{O(T)}$.

## 3. Interpolacja tylko w środkach

W każdym środku zamiast $N_n$ węzłów bierzemy jeden z krotnością
$$
 m=\lceil R/T^{1+\epsilon/2}\rceil .
$$
Istnieje wielomian $P$ o normie $e^{o(R)}$ na ustalonym dysku testów, zgodny do rzędu $m-1$ z $1/\widetilde W$ w $y_*$ i z zerem we wszystkich innych środkach. Istotnie w całce Newtona okrążamy $y_*$ okręgiem promienia $1/(4T^2)$. Inne środki są w odległości co najmniej $1/T$ od niego. Mianowniki oraz rozwinięcie iloczynów na ustalonym dysku kosztują w logarytmie $O(Tm\log T)=o(R)$, bo środków jest $O(T)$, a dane mają normę $e^{o(R)}$.

W każdej grupie funkcja $\widetilde W P-\mathbf1_{n=n_*}$ ma zero rzędu co najmniej $m$ w środku i normę $\le e^{CR+o(R)}$ na jego dysku. Przez zasadę maksimum po podzieleniu przez odpowiednią potęgę, na każdym rzeczywistym węźle tej grupy mamy
$$
 \left|\widetilde W(x_{nj})P(x_{nj})-\mathbf1_{n=*}\right|
 \le e^{CR+o(R)}(4T e^{-(aT)^{1+\epsilon}})^m
 \le e^{-c_1 R T^{\epsilon/2}} .\tag{214.3}
$$
Błąd po sumowaniu z modułami współczynników rośnie o czynnik co najwyżej $e^{O(T)}$. Tym samym
$$
 \left|\sum_{n,j} P_{nj}\widetilde W(x_{nj})P(x_{nj})\right|
 \ge e^{-K n_*}-e^{-c_1 R T^{\epsilon/2}+O(T)}
 \ge \tfrac12 e^{-K n_*}.
$$
Po normalizacji testu dostajemy dolną osłonę $e^{-o(R)}$ potrzebną w CXXXVI §3. Samo (214.3) jest lematem interpolacyjnym przy wypisanych osłonach na dyskach. Nie aproksymujemy przez jeden składnik na poziomie wyznacznika i nie zmieniamy oryginalnej sumy przy przejściu do znaku.

## 4. Powrót do profilu

W (135.1) i na bokach prostokątów CXXXVI §4 stosujemy nadal sumę modułów **oryginalnych** pojedynczych wag. Koszt $O(T)$ w logarytmie jest $o(R)$. Po normalizacji w maksimum dostajemy (135.2) jak dla wag pojedynczych, gdyż każda ma koszt nieujemny, a koszty zerowe dają osłonę z góry. Jedyna potrzebna dolna osłona normy w §3 tamtej notatki pochodzi teraz z (214.3). Zatem (136.1), wybór schodkowy, zamrożenie i przejście do dwóch znaków pozostają takie same. Daje to (214.1) przy wskazanych wejściach. Dla dodatnich współczynników 1 również surowy profil bloków dąży do $\mathcal C(k)$ przez moment zerowy i gęstość położeń.

**Granica metody.** Nie ma sprzeczności z (205.3). Zamiast dowolnych dokładnych danych na wszystkich węzłach wymagamy jednego przybliżenia stałej po przemnożeniu przez konkretną funkcję. W (214.2) istotne są zarówno szerokość, jak i niezanikanie sumy. Dla rozproszonych $j^\delta$ przy $\delta<\sigma_k$ osobny argument dają [CCXXV](ALFA_CCXXV.md) i [CCXXVI](ALFA_CCXXVI.md). Szersze skupiska bez tych warunków nie należą do klasy (214.2).
