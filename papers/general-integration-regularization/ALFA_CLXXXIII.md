# Alfa CLXXXIII · dokładne minima dla dwóch wag po obu stronach progu

17 grudnia 2026 · C · [Próg](ALFA_CLXXXII.md) · [Certyfikat całkowitoliczbowy](check_alfa_clxxx.py)

**Wynik bez hipotez konturowych.** Dla $r=2$, $k=1/3$ i $f_c(t)=e^{cv}(e^{-Y}+e^{-2Y})$, $v=t^{1/3}$, $Y=e^v$, otrzymujemy
$$
 1.65956<c_*<1.65958,\qquad
 m_{f_c}(2)=\begin{cases}
 1,&1.65\le c<c_*,\\
 0,&c\ge c_* .
 \end{cases}\tag{183.1}
$$
W szczególności dokładne minima dla dwóch wymiernych parametrów $1.65,1.66$ wynoszą 1 i 0. Nie rozstrzygamy tu wszystkich $c<1.65$.

## 1. Wartość bez całkowania

W CLXXXII przy $k=1/3$ mamy
$$
 H(v)=(1-v/2)A+(v/2)Y^2p(1-p),\quad A=Y(1+p),\quad p=e^{-Y}/(1+e^{-Y}).
$$
Dla $v\ge4$ mamy $H<0$ analitycznie. W punkcie $957/1000$ dolna osłona jest większa niż $1.65956$. Na $[0,3/2]$ górna osłona jest mniejsza niż $1.65958$, a na $[3/2,4]$ mniejsza niż $1.65$. Procedura sprawdza te dwie ścisłe nierówności przez podział na połowy do uzyskania zapasu, łącznie 2987 końcowych odcinków. To pokrycie odcinków, nie próbkowanie samych końców. Kryterium CLXXXII §1 daje drugą gałąź i wyklucza 0 dla pierwszej.

## 2. Jedno całkowanie wystarcza

Niech $F_c(v)=f_c(v^3)$, $G_c(v)=\int_v^\infty 3s^2 F_c(s)\,ds$. Dla $v\ge3/2$ i $1.65\le c\le1.66$ mamy $H<c$ na całej dalszej półosi, co zapewnia ścisły znak przez CLXXXII §2. Dla $0<v<3/2$ potrzebujemy
$$
 3v^2 F_c(v)+(c-A(v))G_c(v)>0 .
$$
Gdy $A<c$, wystarcza dodatniość obu funkcji. Iloraz $G_c/F_c$ rośnie po $c$, ponieważ w jego całce parametrem steruje czynnik $e^{c(s-v)}$. Zatem dla $a=1.65$, $b=1.66$ wystarczy sprawdzić tam, gdzie $A\ge a$,
$$
 3v^2 F_b(v)-(A(v)-a)G_b(v)>0.\tag{183.2}
$$
Dla $s\ge4$ mamy $F_b(s)\le F_b(4)e^{-(s-4)}$ przez $Y(4)-b>1$, stąd $G_b(4)\le78 F_b(4)$. Zaczynając od tej osłony, dodajemy kolejno na 8192 przedziałach długości $1/2048$ od prawej do lewej na $[0,4]$ iloczyn $(h^3-l^3)\sup_{[l,h]} F_b$ z osłoną górną supremum. Wynik przy $l$ ogranicza $G_b$ z góry na całym przedziale. W (183.2) zastępujemy $v$ przez $l$ w pierwszym czynniku, $F_b$ przez osłonę dolną i $A,G_b$ przez górne. Na sprawdzanych odcinkach z $l<3/2$ i górną osłoną $A$ co najmniej $a$ pozostaje więcej niż $17/1000$ zapasu. To daje pierwszą gałąź (183.1).

## 3. Odtworzenie

Uruchomić bez optymalizacji Pythona w katalogu planu, z zainstalowanym SymPy.

~~~bash
python3 check_alfa_clxxx.py
~~~

Wszystkie końce w certyfikacie są całkowitymi wielokrotnościami $10^{-24}$. Dla $0\le x\le64$ obliczamy szereg $e^{x/64}$ do stopnia 24 z zaokrągleniem w dół i w górę na każdym kroku. Ogon jest mniejszy niż $2/25!<10^{-24}$. Po sześciu podniesieniach do kwadratu z zaokrągleniem na zewnątrz otrzymujemy osłony $e^x$, a dla ujemnych argumentów odwracamy przedział. Mieszany znak $1-v/2$ jest uwzględniony przez wszystkie cztery iloczyny końców. Skrypt sprawdza też osiem wyznaczników gaussowskich z CLXXX i piętnaście redukcji stopnia z CLXXXI. Ta ostatnia kontrola symboliczna nie jest potrzebna do (183.1).
