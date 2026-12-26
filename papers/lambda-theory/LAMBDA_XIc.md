# Lambda XI c. Jakiej informacji nie zachowuje przybliżenie theta

26 grudnia 2026 · kontrola logiczna [XI](LAMBDA_XI.md) i [X §6](LAMBDA_X.md) · projekt do recenzji

W przykładzie z X §6 pierwsza pochodna jądra w zerze była niezerowa. Tutaj zachowujemy parzystość, wszystkie pochodne nieparzyste w zerze, względną kontrolę wszystkich kolejnych całek i dowolnie długi **ustalony** początek danych X (4). Zmieniamy dokładną funkcję. Wniosek dotyczy zakresu metody i niczego nie rozstrzyga o położeniu zer samej dzeta.

## 1. Twierdzenie

Ustalmy $0<\varepsilon<1$, liczbę naturalną $J$, wysokość $H>0$ i $0<b<1$. Istnieje gładka dodatnia parzysta gęstość $\theta_*$, której transformata $A_*(z)=\int\theta_*(v)e^{izv}dv$ spełnia następujące warunki.

* Dla każdego $v$ mamy $|\theta_*(v)-\theta(v)|\le\varepsilon\theta(v)$. Co więcej, $\theta_*/\theta\to1$ na obu końcach osi.
* Dla każdego $j\ge1$ i każdego $v$ mamy $|I^j\theta_*(v)-I^j\theta(v)|\le\varepsilon I^j\theta(v)$ dla kolejnych całek ogonowych. Pochodne nieparzyste obu gęstości w zerze znikają.
* $A_*(z)-A(z)=O(z^{2J+2})$ przy zerze. Zatem wszystkie macierze z X (4)–(5) zależne od obcięcia $m\le 2J+2$ są identyczne przy tych samych parametrach, gdzie wzór jest określony.
* Listy zer w $|\Re z|\le H$ pozostają identyczne z krotnościami. Zmienia się jedynie skończony zbiór poza tym pasem, wszystkie zera nadal leżą w $|\Im z|<1$. Pojawia się czwórka $\pm x\pm ib$ z $x>H$.

Dla tego **ustalonego po skonstruowaniu** jądra w procedurze XI przy $U=L$ maksymalna strata przekracza każdą potęgę $L$ od dostatecznie dużego $R$. Rząd, od którego widać różnicę, nie musi być jednostajny względem $J,\varepsilon,H,b$.

## 2. Kontrolowane dzielenie transformaty

Niech $F(z)=\int f(v)e^{izv}dv$ i $F(a)=0$ dla rzeczywistego $a$. Jak w XI §2 transformacie $F(z)/(z-a)$ odpowiada
$$
 D_a f(v)=-i e^{-iav}\int_{-\infty}^v f(s)e^{ias}\,ds .
$$
Dla $v\ge0$ używamy przeciwnej całki od $v$ do nieskończoności. Z porównania ogonów XI (3) wynika przy $|f|\le K\theta$
$$
 |D_a f(v)|\le C K \theta(v)e^{-4|v|}.
 \tag{1}
$$
Istotnie w oszacowaniu XI §2 stosujemy $e^{4y}-1\ge4y$ i całkujemy $\exp(-(4\pi e^{4|v|}-9)y)$ dla $y\ge0$. Stała nie zależy od rzeczywistego $a$. Dla samej theta mamy ponadto
$$
 |D_a\theta(v)|\le C\theta(v)/|a|\quad(a\ne0).
 \tag{2}
$$
Całkujemy przez części na odpowiedniej półosi od $v$ na zewnątrz. Potrzeba oszacowania $\int_{|v|}^\infty|\theta'(s)|ds\le C\theta(v)$. Na dodatniej półosi zróżniczkowanie szeregu daje $|\theta'(s)|\le C e^{13s-\pi e^{4s}}$, przez sumowalność $\sum n^6 e^{-\pi(n^2-1)}$. Po podstawieniu $y=e^{4s}$ wystarcza $\int_Y^\infty y^{9/4}e^{-\pi y}dy\le C Y^{9/4} e^{-\pi Y}$ dla $Y\ge1$, co daje tezę przez XI (3).

## 3. Zmiana dwóch par wysoko na osi

Korzystamy z klasycznego [wyniku Conreya, s. 1](https://aimath.org/~kaur/publications/24.pdf#page=1) o dodatniej proporcji prostych zer na prostej oraz wzoru Riemanna–von Mangoldta. W szczególności liczba prostych dodatnich rzeczywistych zer $A$ do $T$ rośnie szybciej niż $T$. Wybieramy $J+1$ różnych takich zer $a_i>H+1$ i następnie dowolnie wysoko dwa dalsze $r_1<r_2$ z $r_2-r_1\le1$. Gdyby od pewnego miejsca wszystkie sąsiednie odstępy były większe od 1, liczba punktów byłaby $O(T)$.

Niech $y=z^2$, $x=\sqrt{r_1r_2-b^2}$, $w=x-ib$. Czynnik
$$
 F(y)=\frac{(y-w^2)(y-\bar w^2)}
             {(y-r_1^2)(y-r_2^2)}
 =1+\frac{\Delta y}{(y-r_1^2)(y-r_2^2)},
 \qquad \Delta=(r_2-r_1)^2+4b^2\le5
 \tag{3}
$$
ma $F(0)=1$. Tutaj $\Delta$ jest tylko współczynnikiem tej tożsamości. W iloczynie $A_1(z)=A(z)F(z^2)$ usuwamy wybrane zera i dodajemy wskazaną czwórkę. Wystarczy, by jej krotność wzrosła, nawet gdyby była już obecna.

Ważna jest kontrola niezależna od odwrotności odstępu $r_2-r_1$. Używamy
$$
 \frac{z^2}{(z^2-r_1^2)(z^2-r_2^2)}
 =\frac14\sum_{\sigma,\tau\in\{-1,1\}}
 \frac1{(z-\sigma r_1)(z-\tau r_2)} .
$$
Pierwsze dzielenie podlega (2), a drugie (1), ponieważ drugie zero pozostało po pierwszym dzieleniu. Otrzymujemy gęstość $\theta_1$ o transformacie $A_1$, przy czym
$$
 |\theta_1(v)-\theta(v)|\le C r_1^{-1} e^{-4|v|}\theta(v).
 \tag{4}
$$
Jest rzeczywista i parzysta przez symetrię transformaty i jednoznaczność Fouriera. Gładkość wynika z całkowej konstrukcji.

## 4. Zachowanie początkowych momentów co do wartości

Kładziemy $P(y)=\prod_{i=1}^{J+1}(1-y/a_i^2)$ i
$$
 P_*(y)=P(y)+[P(y)(1/F(y)-1)]_{\le J},
 \qquad A_*(z)=A_1(z)\frac{P_*(z^2)}{P(z^2)} .
$$
Nawias oznacza wielomian Taylora w zerze do stopnia $J$. Zatem $F(y)P_*(y)/P(y)=1+O(y^{J+1})$, a wyraz wiodący stopnia $J+1$ pozostaje bez zmian. Na $|y|\le1$ mamy $1/F(y)-1=O(r_1^{-4})$ z (3), więc wszystkie zmienione współczynniki są $O_{P,J}(r_1^{-4})$ od pierwotnych. Biorąc rozłączne przedziały wokół prostych pierwiastków $a_i^2$ w $(H^2,\infty)$ i zachowując znaki na ich końcach, dostajemy dokładnie $J+1$ prostych dodatnich pierwiastków $P_*$. Przy dużym $r_1$ żaden z tych przedziałów nie zawiera $r_1^2,r_2^2$. Nie pojawiają się dodatkowe zera nierzeczywiste z tej korekty.

Ponieważ zmiana licznika ma stopień mniejszy od mianownika, rozkład na ułamki proste daje
$$
 \frac{P_*(z^2)}{P(z^2)}
 =1+\sum_{i=1}^{J+1}\frac{c_i}{z^2-a_i^2},
 \qquad |c_i|\le C_{P,J} r_1^{-4}.
$$
Do każdego składnika stosujemy dwukrotnie (1) w punktach $a_i,-a_i$, które pozostały zerami $A_1$. Z (4) uzyskujemy
$$
 |\theta_*(v)-\theta(v)|\le C_{P,J}r_1^{-1}e^{-4|v|}\theta(v).
$$
Wybieramy dostatecznie duże $r_1$. Normalizacja wynika z $A_*(0)=1$. Dodatniość i oszacowanie każdej kolejnej całki ogonowej wynikają z nierówności punktowej przez całkowanie z nieujemną wagą. Równość początkowych momentów i parzystość wynikają z konstrukcji.

## 5. Co wynika dla testu straty

Dokładna forma $B_*$ ma wkład nowej pary. Dla dolnego oszacowania XI (2) potrzebne były jedynie porównanie (3) w XI, parzystość, zliczanie zer i ograniczony pas. Pozostają w mocy. Dla formy obciętej działa też dowód X (6). Istotnie $A_*/A$ jest ustaloną funkcją wymierną, na linii $\Im z=2$ bez zer i biegunów, dążącą do 1. Zarówno ona, jak i jej odwrotność i pochodna logarytmiczna są tam ograniczone. Na dużych pionach również jest ograniczona jej pochodna logarytmiczna. Dla oszacowania współczynników wystarcza porównanie jąder i dodatniość. Zatem przy $U=L$ otrzymujemy $\ell_{1,*}\ge c_* R^{4b}L^{-b/2}$ dla dużych $R$.

**Kolejność kwantyfikatorów.** Dla każdego skończonego zakresu danych można znaleźć inne jądro. Nie istnieje tu konstrukcja zachowująca naraz wszystkie momenty, bo równość całego szeregu Taylora wymusiłaby $A_*=A$. Wynik nie wyklucza dowodu jednostajnego wykorzystującego dokładny wzór theta na każdym poziomie. Nie przenosimy na zmienione jądro arytmetycznego wzoru XI b (6), znaków wszystkich minorów Deficytu I ani wniosków o siodłach Tempa.
