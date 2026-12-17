# Alfa CLXXXII · granica rozstrzygania zer z samych przybliżeń

17 grudnia 2026 · C · [Test skończony](ALFA_CLXXXI.md) · [Dwie wagi](ALFA_CLXI.md) · [Kontrola](check_alfa_clxxx.py)

**Twierdzenie.** Przy dowolnym ustalonym obliczalnym $0<k<1/2$, również $k=k_c$, istnieje rodzina z dwiema wagami, w której przy $r=2$ minimum skacze z 0 do 1. Na granicy jest dokładne zero wewnętrzne, a wyższy poziom ma ścisły znak. Nie istnieje jeden algorytm wyznaczający zawsze minimum z programów zwracających dowolnie dokładne przybliżenia rzeczywistych współczynników z gwarancją błędu. Dotyczy to nawet danych z obietnicą, że minimum należy do $\{0,1\}$.

## 1. Próg wewnętrzny

Niech $v=t^k$, $Y=e^v$, $p=1/(1+e^Y)$ i
$$
 f_c(t)=e^{cv}\big(e^{-Y}+e^{-2Y}\big),\qquad
 A(v)=Y(1+p),\qquad
 H(v)=\frac{(1-k) A(v)-kv A'(v)}{1-k}.
$$
Mamy $A'=Y(1+p)-Y^2p(1-p)$ oraz
$$
 (\log f_c)''=k(1-k)t^{k-2}(H(v)-c).
$$
Zatem $SR_2(f_c)$ jest równoważne $c\ge c_*=\max_{v\ge0}H(v)$ przez $T_{2,0}=-f_c^2(\log f_c)''$ i (67.1). Równoważność wynika też wprost z monotoniczności przyrostów logarytmu.

W zerze $H(0)=1+p(0)$ i $H'(0)=(1-2k)(1+p(0)^2)/(1-k)>0$. Dla $v\ge2(1-k)/k$ mamy
$$
 (1-k)H(v)=Y(1+p)(1-k-kv)+kvY^2p(1-p)<0
$$
przez $Yp\le Ye^{-Y}\le1/e<1/2$. Wobec tego $c_*>H(0)$, maksimum jest we wnętrzu i jest obliczalne. Można ograniczyć pochodną na jawnym zwartym odcinku przez podstawienie osłon $Y\le\exp(2(1-k)/k)$ i $0\le p\le1$ do wzoru na $H'$. Siatka z tą osłoną i kontrolowanym błędem wartości daje dowolną dokładność bez identyfikowania maksymalizatora. Przy $c=c_*$ wyznacznik ma zero wewnętrzne i jest dodatni blisko obu końców.

## 2. Ten sam poziom wyżej

Niech $g_1=I f_c$ i $l=\log f_c$. Mamy
$$
 T_{2,1}=f_c^2+f_c' g_1
 =f_c(t)\int_t^\infty f_c(s)(l'(t)-l'(s))\,ds .
$$
Przy $c_*$ pochodna $l'$ maleje ściśle, ponieważ $H$ jest analityczna i nie jest stała na przedziale. W szczególności $T_{2,1}>0$. Dla $c$ dostatecznie bliskich $c_*$ przy małych $v$ mamy $c>A(v)$, więc $f_c'>0$. Przy $v\ge2(1-k)/k$ mamy $l''<0$ na całej dalszej półosi, co daje ścisłość z całki. Na pozostałym zwartym przedziale $T_{2,1}$ zależy ciągle od $c,t$ przez wspólną całkowalną majorantę. W konsekwencji dla pewnego $\epsilon>0$
$$
 m_{f_c}(2)=\begin{cases}
 0,& c=c_*,\\
 1,& c_*-\epsilon\le c<c_* .
 \end{cases}\tag{182.1}
$$
Można ustalić jedną dodatnią wymierną $\epsilon$ wewnątrz tego zakresu. Taką liczbę można również znaleźć, zmniejszając próbny przedział parametru i równolegle zagęszczając skończone pokrycia zwartej części z dolną osłoną $T_{2,1}$. Całkę $g_1$ przybliżamy po zmianie na $v$ z ogonem ograniczonym całką z $e^{-v}$ od dostatecznie dużego punktu, przez dominację $e^v$ nad wyrazami liniowymi i logarytmicznymi w wykładniku. Ścisłe nierówności w otoczeniu $c_*$ gwarantują zakończenie.

## 3. Dlaczego zawsze dokładny wynik jest niemożliwy w tym modelu

Dla dowolnego programu ustalmy $d=0$, jeśli nigdy się nie zatrzyma, i $d=2^{-n}$, gdy zatrzyma się w kroku $n\ge1$. Liczba $c=c_*-\epsilon d$ jest jednostajnie obliczalna. Aby osiągnąć błąd $2^{-N}$, przybliżamy $c_*$ do połowy budżetu i symulujemy program do kroku $M$ z $\epsilon 2^{-M}<2^{-N-1}$. Jeśli do tego czasu się nie zatrzymał, na potrzeby przybliżenia przyjmujemy $d=0$. Z (182.1) zawsze poprawny wynik rozstrzygałby zatrzymanie programu. Jest to niemożliwe przez argument przekątniowy, bo program zatrzymujący się dokładnie wtedy, gdy taki test dla niego samego przewiduje brak zatrzymania, daje sprzeczność.

**Granica wniosku.** Przeszkoda dotyczy dowolnych obliczalnych danych rzeczywistych podanych przez przybliżenia. Nie wyklucza algorytmu dla danych wymiernych, jednej ustalonej funkcji ani samego pasa (50.1) dla wielkich rzędów. W (182.1) zmieniamy $c$ przy ustalonym $k$, a nie $k$ jak w CLXI. W CLXXXI dokładne porównania są jawną dodatkową operacją.
