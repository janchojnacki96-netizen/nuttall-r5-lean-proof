# Alfa XXXV · pełna theta poza całkowitymi i połówkowymi potęgami

16 grudnia 2026 · [G06 i G07](STATUS.md) · [Lemat brzegowy](ALFA_XXXIII.md) · [Zakres dodatni](ALFA_XXXIV.md) · [Testy](check_alfa_xxxiii_xxxv.py)

**Twierdzenie XXXV.1 · projekt dowodu do niezależnego audytu.** Dla pełnej funkcji

$$
\Phi(v)=\sum_{j\ge1}e^v x_j(2x_j-3)e^{-x_j},\qquad
x_j=\pi j^2 e^{4v},\qquad f_k(t)=\Phi(t^k)
$$

i każdego ustalonego $k>0$ takiego, że $2k$ nie jest liczbą całkowitą, otrzymujemy

$$
\boxed{m_{f_k}(r)=2r+O_k(r/\log r),\qquad
\lim_{r\to\infty}\frac{m_{f_k}(r)}r=2 .} \tag{35.1}
$$

Obejmuje to np. $k=1/3,3/4,4/3,\sqrt2$. W połączeniu z [XXI](ALFA_XXI.md) i [XXV](ALFA_XXV.md) mamy w PR #241 argumenty za współczynnikiem 2 dla wszystkich ustalonych $k>0$ poza $1/2$ i $1$. Te dwa wykładniki są przedmiotem wcześniejszych odrębnych prac. Niniejsza notatka nie dowodzi ich twierdzeń. Nie wynika z niej również, że dla wykładników z (35.1) deficyt ma ten sam znak lub stałą wiodącą co w (21.2).

## 1. Co trzeba sprawdzić dla szeregu

Rozważmy ogólniej $F(v)=e^{cv}\sum_{j\ge1}P_j(e^{b_0v})\exp(-a_j e^{b_0v})$ z $b_0>0$, $c\in\mathbb R$, $0<a_1<a_2<\cdots$. Zakładamy jak w XXV §1 wielomianowy wzrost liczby $a_j$ do danego progu, wspólne ograniczenie stopni i wielomianową w $1+a_j$ osłonę współczynników, $P_1\ne0$ i $F(v)>0$ dla $v\ge0$. Nie wymagamy analityczności $F(t^k)$ w zerze. Zakładamy tylko dla **dolnej** granicy, że

$$
\text{istnieje }l\ge1\text{ takie, że }[v^l]F(v)\ne0
\quad\text{oraz}\quad kl\notin\mathbb Z. \tag{35.2}
$$

Szereg definiuje funkcję holomorficzną w otoczeniu zera w zmiennej $v$ dzięki zbieżności normalnej przy $\Re e^{b_0v}>0$. Dla każdego ustalonego $k>0$ pokażemy (34.2) także dla tego szeregu. Gdy obowiązuje (35.2), wybór najmniejszego takiego $l$ i $\mu=kl$ w XXXIV §3 daje następnie $m_{F(t^k)}(r)=2r+O_f(r/\log r)$ z [XXXIII](ALFA_XXXIII.md). Współczynnik $c_{\rm frac}$ liczymy z $[v^l]F$ bez dodatkowego $b_0^l$, bo $F$ zawiera już skalę. Do tego zastosowania nie potrzebujemy $F$ całkowitej ani argumentu XXIX o obrocie. Przenoszenie granicy z kolejnych obcięć szeregu wymagałoby jednostajności, której nie używamy.

**Rzeczywista półoś i małe rozmiary.** Jeżeli $Y=e^{b_0v}$, to dla $\Re Y\ge1$ i pewnych stałych $C,D$ mamy

$$
\sum_{j\ge j_0}|P_j(Y)e^{-a_jY}|
\le C(1+|Y|)^D e^{-a_{j_0}\Re Y},\qquad j_0=1,2 .
\tag{35.3}
$$

Po wyjęciu wykładnika wystarcza zsumować $(1+a_j)^D e^{-(a_j-a_{j_0})}$ przez podział na przedziały jednostkowe. W szczególności na rzeczywistej półosi
$F(v)\le C\exp(\nu b_0 v-a_1 e^{b_0 v})$ z $\nu=c/b_0+\deg P_1$. Używamy dokładnego stopnia pierwszego wielomianu dla pierwszej wagi. Przy $j\ge2$ dodatkowy wykładnik pochłania różnicę stopni. Dodatniość $F$ wymusza dodatni wiodący współczynnik $P_1$. Na dysku z XXXIV §1 przy dużym $t$ mamy $\Re Y\ge e^{b_0 t^k}/2$. Z (35.3) dla $j_0=2$ względny koszt wszystkich dalszych składników jest tam wykładniczo mały w $e^{b_0t^k}$. Te same osłony działają w lokalnym oknie wielomianu z XVIII §2, gdzie $v$ jest potęgą argumentu bliskiego $s$. Otrzymujemy dane z XXXIV §1 dla każdego ustalonego $k>0$, w tym spadek na części ujemnej zmiennej $y$ przy $k<1$. Wszystkie całki iterowane są skończone.

**Pasy deformacji w XXXIV §2.** W zmiennej $z=s+iy$ mamy $Y=e^{L+s+iy}$. W części skończonej drogi $s\ge-L/2$, $\cos y\ge c_V a$, gdzie $a$ jest częścią rzeczywistą końca łuku, $a L\to\infty$. Na wysokim pionie, gdy potrzebne jest przesunięcie, $s\ge z_b$ z $z_b/L\to0$, $\cos y\ge\cos\omega>0$. W obu przypadkach $\Re Y\ge1$ dla dużego $q$ na całym pasie. Z (35.3), po podzieleniu przez $N_0$, otrzymujemy (34.5) ze stałą potęgą $q$ przez $L=O(\log q)$ i $s\ge-L/2$. Przy siodle dla $|s-\sigma|\le1$ składniki od drugiego mają dodatkowy spadek $(a_2-a_1)e^{L+s}\cos\psi\ge c q\varepsilon u$, co pochłania potęgi $q$. Na końcu w nieskończoności łącznik znika z tym samym oszacowaniem. Gdy używamy tylko rzeczywistego odcinka od zera, wystarcza osłona na półosi. Nie przedłużamy szeregu poza obszar zbieżności.

Geometria z XXI i normalizacja z XXXIV §2 korzystają z potencjału pierwszej wagi. Powyższe osłony dają wszystkie potrzebne wystąpienia (34.5), w tym dojście i wysokie piony. W szczególności w (31.1) całkujemy pełną sumę na rzeczywistym odcinku od $x_0$, a geometryczną deformację uzasadnia zbieżność normalna na obszarach opisanych powyżej. Tym samym argument sprzeczności z (34.3) dowodzi (34.2) dla szeregu. Założenie (35.2) pozostaje do sprawdzenia dla konkretnej funkcji.

## 2. Druga pochodna pełnej theta

W przypadku $\Phi$ mamy $b_0=4$, $c=1$, $a_j=\pi j^2$, $P_j(Y)=a_jY(2a_jY-3)$. Założenia sumacyjne są spełnione, na półosi każdy składnik jest dodatni. Z parzystości z [XVIII §6](ALFA_XVIII.md) mamy $\Phi'(0)=0$. Pokażemy wprost, że $\Phi''(0)<0$.

Dla $x=\pi j^2$ po dwukrotnym zastosowaniu $1+4x\,d/dx$ do $x(2x-3)e^{-x}$ dostajemy

$$
\Phi''(0)=\sum_{j\ge1}x(32x^3-224x^2+330x-75)e^{-x}.
$$

Wolno różniczkować z uwagi na lokalną zbieżność normalną. Używamy $3.1<\pi<3.2$, $\exp(1)>2.7$ i $\exp(3.2)<27$. Dla $j=1$ nawias jest mniejszy niż

$$
32(3.2)^3-224(3.1)^2+330(3.2)-75<-120 ,
$$

więc wkład wynosi mniej niż $-360/27$. Dla $j\ge2$ nawias jest mniejszy od $32x^3$. Zatem ogon jest z góry ograniczony przez

$$
32(3.2)^4\sum_{j\ge2}j^8(2.7)^{-3j^2}<6,
$$

bo pierwszy wyraz z mnożnikiem jest mniejszy niż $5.8$, a kolejne ilorazy są co najwyżej $(3/2)^8(2.7)^{-15}<1/1000$. Stąd $\Phi''(0)<0$. Rachunek wielomianu i nierówności sprawdza [skrypt](check_alfa_xxxiii_xxxv.py) z użyciem liczb wymiernych.

Dla $2k\notin\mathbb Z$ pierwsza niecałkowita potęga ma zatem postać $\Phi''(0)t^{2k}/2$. W (35.2) wystarczy $l=2$. Otrzymujemy (35.1). Jeśli $2k$ jest całkowite, wszystkie potęgi w rozwinięciu są całkowite przez parzystość. Ta różnica wyjaśnia konieczność rozdzielenia dowodów nawet wtedy, gdy współczynniki wiodące ostatecznie się zgadzają.

## 3. Otwarte pytanie

W (35.1) brakuje rozstrzygnięcia znaku i skali $2r-m_{f_k}(r)$ wewnątrz pasma $O_k(r/\log r)$. W (34.3) odrzucono tylko ciągi z $(1-p/q)\log q\to+\infty$. Przy wartości ograniczonej koszt pochodzący z początku półosi wymaga dokładniejszej analizy. Osobno pozostaje problem pojedynczej wagi przy całkowitym $k\ge2$, dla której deficyt należy mierzyć względem $r$.
