# Alfa CCVI · zerowy profil sam wymusza niecałkowitą potęgę

17 grudnia 2026 · [A5](PLAN_ABC_PO_CXCVIII.md) · [Dane](ALFA_XXXV.md) · [Profil](ALFA_CLXXVII.md) · [Interpolacja](ALFA_CCV.md)

**Twierdzenie.** Przy danych XXXV §1, $0<k<1/2$ i (176.1) na badanym ciągu rzędów, dla dowolnych cięć CLXXVI zachodzi implikacja
$$
 \liminf M_{\rm bl}(r)<\mathcal C(k):=R_k(\sigma_k)
 \quad\Longrightarrow\quad
 \exists l\ge1:\ [v^l]F(v)\ne0,\quad kl\notin\mathbb Z .\tag{206.1}
$$
W szczególności przy zerowym profilu (35.2) jest automatyczne. Nie potrzebujemy (193.1), oszacowania odstępów ani twierdzeń o macierzach. Gdy (35.2) zawodzi, każda taka rodzina profili zbiega do pełnego maksimum. Nie twierdzimy, że w tym ostatnim przypadku istnieje przykład bez (35.2).

## 1. Pas drogich bloków

Piszemy $T=\log r$, $R=r/T$, $Y=e^{b_0v}$, $x_j=\log(a_j/a_1)/T$. Funkcja
$$
 F(v)=e^{cv}\sum_j P_j(Y)e^{-a_jY}
$$
jest holomorficzna w otoczeniu zera i dąży do zera na dodatniej półosi przez (35.3). Dane niezerowe grupujemy jak w (176.3). Z (77.3) i założenia wybieramy podciąg, $\eta>0$ i $0<\alpha<\beta<1$ tak, że na całym $[\alpha,\beta]$ mamy $R_k(s)\ge M_{\rm bl}(r)+\eta$. Dla każdego niepustego bloku ze środkiem w tym pasie
$$
 D_B\ge 2\eta v_\alpha R/k .
$$
Na dowolnym ustalonym dysku $|v|\le K$ norma testu $H(x)=\exp(-a_1 e^{Tx}Y)$ na $|x-\xi_B|\le 4/T^2$ jest co najwyżej $\exp(C_K r^\beta)$. To działa także przy ujemnej części rzeczywistej $Y$. Z (205.1) i dokładnej tożsamości w (176.3) suma tych bloków wraz z $e^{cv}$ jest co do modułu $\le\exp(-c_1 R)$ dla dużych rzędów. Bloków jest $O(T^2)$. Wystarczyłoby tu samo jednostajne $n_B\log T=o(R)$ w pasie i osłona ciągu kosztów jak powyżej.

Zachowujemy pierwszą wagę oraz bloki o środkach $<\alpha$. Otrzymujemy funkcje całkowite $F_r$ z tym samym mnożnikiem $e^{cv}$. Wybieramy $\alpha<\alpha'<\beta'<\beta$. Na dowolnym ustalonym dysku o promieniu $K$ i na pewnym dysku o promieniu $\rho>0$ odpowiednio
$$
 \sup_{|v|\le K}|F_r(v)|\le \exp(C_K r^{\alpha'}),\qquad
 \sup_{|v|\le\rho}|F(v)-F_r(v)|\le \exp(-c_2 r^{\beta'}).\tag{206.2}
$$
Pierwsza osłona wynika z $a_j\le a_1 r^{\alpha+O(T^{-2})}$ i wzrostu wielomianowego danych. Dla drugiej ustalamy $\rho$ z $\Re Y\ge1/2$. Pozostałe za pasem wagi, także $x_j\ge1$, mają $a_j\ge a_1 r^{\beta-O(T^{-2})}$. Ich sumę modułów szacujemy przez wyjęcie $e^{-a_j/4}$ i zsumowanie reszty przez XXXV. Suma w samym pasie ma już mocniejszą osłonę. Te same odcięcia dają $F_r(v)\to F(v)$ dla każdego ustalonego rzeczywistego $v$ przez zwykłą zbieżność szeregu.

## 2. Dwa obroty i przesunięcie rzeczywiste

Dla niewymiernego $k$ wystarcza niestałość $F$. Dla $k=a/b$ w postaci nieskracalnej mamy $b\ge3$. Niech $\omega=e^{2\pi i/b}$. Gdyby (35.2) zawodziło, wszystkie niezerowe współczynniki miałyby indeksy podzielne przez $b$. Zatem $F(\zeta v)=F(v)$ przy zerze dla $\zeta=\omega,\bar\omega$. Zmniejszamy w razie potrzeby $\rho$. Dla obu obrotów różnice
$$
 G_{r,\zeta}(v)=F_r(\zeta v)-F_r(v)
$$
są na małym dysku ograniczone przez $2\exp(-c_2 r^{\beta'})$. Na dysku $2K$, $K>\rho$, obowiązuje pierwsza osłona (206.2) z czynnikiem 2. Twierdzenie o trzech okręgach daje
$$
 \log\|G_{r,\zeta}\|_K\le
 \log2-\theta c_2 r^{\beta'}+(1-\theta)C_{2K} r^{\alpha'},
 \qquad \theta=\frac{\log2}{\log(2K/\rho)}>0 .
$$
Zatem obie różnice dążą do zera lokalnie jednostajnie na całej płaszczyźnie. Rozszerzamy osłonę różnicy skończonych sum. Nie zakładamy przedłużenia $F$ poza jej obszar zbieżności.

Niech $\tau=2\pi i/b_0$, $\chi=e^{c\tau}$. Dokładnie $F_r(v+\tau)=\chi F_r(v)$. Dla obu $\zeta$ oraz obu znaków
$$
 F_r(v\pm\zeta\tau)=F_r(\zeta^{-1}v\pm\tau)+o(1)
 =\chi^{\pm1}F_r(v)+o(1).
$$
Błędy są jednostajne na każdym ustalonym dysku. Składamy przesunięcia $+\bar\omega\tau$ i $-\omega\tau$. Mnożniki się skracają, a suma przesunięć jest **rzeczywista i dodatnia**,
$$
 L=(\bar\omega-\omega)\tau=4\pi\sin(2\pi/b)/b_0 .
$$
Przechodzimy do granicy tylko w $v,v+L$ dla rzeczywistego $v\ge0$. Dostajemy $F(v+L)=F(v)$. Iteracja daje $0<F(0)=F(nL)\to0$, sprzeczność. Dowodzi to (206.1). Argument działa dla każdej wymiernej potęgi o mianowniku co najmniej trzy, o ile mamy osłony pasa z §1.

## 3. Zastosowanie w A

Dla $a_j=j$ i $a_j=j/\log(j+1)$ liczność do $X$ wynosi odpowiednio $O(X)$ i $O(X\log(2+X))$, w drugim przypadku przez podstawienie $j=\lceil 3X\log X\rceil$ i monotoniczność. Na $J\Subset(0,1)$ z prawym końcem $d<1$ nawet po powtórzeniach wystarcza $O(r^d T\log T)=o(R)$ w (176.1). Przy $M_{\rm bl}\to0$ nie da się więc usunąć skoku przez dobór znaków lub wielomianów w żadnym z tych przykładów.

**Wniosek zależny od wcześniejszych prac.** W (177.1) na ciągu z granicą zero stosujemy (206.1), ponieważ $\mathcal C(k)>0$. Na ciągu z granicą powyżej $B_k$ nie potrzeba (35.2). Dodatni brzeg wymaga oddzielnie (188.1). Tak usuwamy dodatkową hipotezę o szeregu Taylora z projektu wzoru w A dla nieskończonych szeregów przy (176.1). Audyt samych wejść analitycznych A1 i A3 pozostaje odrębny.
