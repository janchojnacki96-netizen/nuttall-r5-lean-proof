# Alfa CLXXII · pion z łukiem przy rosnącej skali

17 grudnia 2026 · B · [Dane](ALFA_CLXXI.md) · [Dwa siodła](ALFA_CLXXIII.md)

Zachowujemy dane CLXXI, teraz $c/b\to\infty$ i $c\to0$. Piszemy
$$
 U=\log(\sqrt2/c),\quad D=T c^{2k},\quad
 q=r+\frac r{kT(U+h)},\quad p=2\lfloor r/2\rfloor,\quad
 s=1-p/q,\quad \tau=s/c,\quad N=qc .
$$
Parametr $h$ przebiega ograniczony przedział, $q$ możemy zaokrąglić w dowolną stronę. Mamy
$$
 \tau\to0,\quad D/W\to\infty,\quad D\tau\sim c^{2k-1}/(kU)\to\infty,
 \qquad J^{-1}-U=\log(c/b)+1-\tfrac12\log 2+o(1)\to\infty .
\tag{172.1}
$$
Pierwsza granica wynika z $c\log(\sqrt2/c)\gg b\log(\sqrt2/b)$ w sensie ilorazu dążącego do nieskończoności. Wystarczy zapisać ten iloraz jako $(c/b)/(1+\log(c/b)/U)$. Ostatnia równość jest z CLVIII. W szczególności $U=O(W)$ i $c^{-1},\tau^{-1},D=O_{\log}(1)$.

## 1. Skala części rzeczywistej

Stosujemy CLXIV i CLXVI z $c$ zamiast $b$, $\ell_j=Z_j/c^2$, $w=v/c$, $x=c^2X$, $\theta=c^2 z$. Dla $z,X$ ograniczonych, $|v|\ge\delta>0$ mamy
$$
 F(v,X)=\frac{2\varepsilon+O(T^{-2})}{c}
 -2\tau\log(v/c)+R_0(v/c)/c+O(\varepsilon/|v|)+vX.
$$
Tu przez (36.3) $R_0(v/c)/c=-2/v+O(c^2/|v|^3)$ zawiera tylko nieparzyste potęgi o rzeczywistych współczynnikach. Zatem część rzeczywista tej ostatniej reszty jest $O_\delta(c^2|\Re v|/|v|^4)$, także blisko osi urojonej. Wynika to wyraz po wyrazie z $|\Re v^{-2j-1}|\le(2j+1)|\Re v|/|v|^{2j+2}$. Ważne jest $\varepsilon/\tau=O(cU)=o(1)$ oraz
$$
 \varepsilon/s=U+h+O(WU/T+c^2 U+1/T)=U+h+o(1)
$$
z (36.1). Na pionie $v=\tau A+it$, dla $A$ w zwartym podprzedziale $(0,\infty)$ i $|t|\ge\delta/2$, rzeczywistego $X$, mamy jednostajnie
$$
 \frac{\Re F}{\tau}
 =2h+\log2-2\log|t|-2A/t^2+AX+o(1).\tag{172.2}
$$
Na zwartych przedziałach zachowujemy pochodne po $t,A,X,z,h$, przy rzeczywistym $q$ bez zaokrąglenia. Dla $h$ używamy $\partial_h s=O(s/U)$ oraz pochodnej równania $L+\log L=\log q-\log(k(1-\theta))$. Reszty (36.3) po parametrach kontrolujemy na stałym obwodzie. Maksima po $t$ wypadają w $\pm\sqrt{2A}$ z ujemną drugą pochodną. Wysokość to $2h-\log A-1+AX$. Dla $X=\mu>0$ optymalny $A=1/\mu$ daje $2h+\log\mu$.

## 2. Ominięcie środka

Część pionu $|v|<\delta$ zastępujemy prawym łukiem $|v|=\delta$, $\Re v\ge\tau A$. Na nim
$$
 \Re F/\tau=2h+\log 2-2\log\delta+
 (\Re v/\tau)(X-2/\delta^2+O_\delta(c^2))+o(1).
$$
Przez $\Re v/\tau\ge A$ mamy dowolny ustalony ubytek dla małej stałej $\delta$. Cała droga w $w$ pozostaje daleko od $K$, nawet gdy $\tau/c$ jest małe. Zmieniamy ją we wpisach przed normalizacją, jak w CLVI §1. Dla każdego ustalonego rzędu pas jest ograniczony w kierunku rzeczywistym, zero po lewej i końce poziome znikają. Na nieograniczonych pionach w (172.2) poza dużym stałym zakresem zachowujemy $-\log |t|$ dla całkowalności.

Przy $A_jY\le rT^4$ mamy $z+(1-\theta)X\le \ell_j+o(1)$ dla $u_j\le T$ przez $D/W\to\infty$, a dla $u_j>T$ prawa strona to $o(1)$. W szczególności $z,X\le1+o(1)$. Przy dużym iloczynie $\Re w\le C/c=O(TW)$, więc działa CLVI §3 na całej drodze. Na łuku wystarcza $D_\theta(w)=O(1)$, a na pionach pozostawiamy całkowalny ogon z (36.3).

## 3. Górna granica

Niech $\eta>0$ będzie małe i ustalone. Bierzemy
$$
 q_+=\left\lceil r+\frac r{kT}
   \max\{M_d+U^{-3},1/(U-\eta)\}\right\rceil .
$$
Dla $p\le r$ w pasie (36.1) używamy drogi z $A=1$, $\tau_0=s_0/c$, gdzie $s_0=1-r/(r+r/(kT(U-\eta)))$. W (172.2) jest to osłona górna z $h=-\eta$ i dzielnikiem $\tau_0$. Istotnie $s\ge s_0$ tylko zmniejsza składnik $-2s\log|w|$. Wyraz $2\varepsilon$ nie rośnie przy większym $q$ dla stałej $\theta$, a błędy są $o(\tau_0)$ przy $s=O(1/T)$ jak w §1. Dotyczy to również łuku. Przy małym iloczynie maksimum jest najwyżej $-2\eta+o(1)$. Liczność $r^{o(1)}$ do $T+4W$ nie narusza zapasu $q_+s_0\eta$. Przy dużym iloczynie sumujemy bezpośrednio jak w §2.

Zatrzymana lista ma zapas co najmniej $U^{-3}/2$ w CXIX §2. Z (172.1) $q_+-q_J\gg r/(TW^2)$, więc skok zatrzymanej części zanika z zapasem przez (38.2)–(38.3) i jednostajne osłony XXXV, CXVIII. Poza pasem i przy $\theta\to1$ używamy pełnej funkcji jak w CXIX. Stąd $m_f(r)\le2q_+$. Przechodząc do granicy górnej, a następnie $\eta\downarrow0$, dostajemy
$$
 \limsup U^2\big(E_r-\max(M_d,1/U)\big)\le0.\tag{172.3}
$$
