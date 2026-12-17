# Alfa LXIV · rozdzielenie obrotów i masa dla parzystych i nieparzystych potęg

17 grudnia 2026 · [Punkt 1](STATUS.md#kolejnosc) · [Kierunki](ALFA_LXIII.md) · [Próg](ALFA_LXV.md) · [Testy](check_alfa_lxiii_lxv.py)

**Projekt argumentu.** Zachowujemy klasę i notację LXIII. Zakładamy $hB/\varepsilon\to H_k$, $\theta=o(\varepsilon)$. Przy nieparzystym $k$ dwa obroty przy tym samym kierunku mają jednakowy pierwszy wyraz w logarytmie modułu. Rozdziela je dopiero wyraz rzędu $q\varepsilon^2$.

## 1. Karta przy wybranym pierwiastku

Piszmy $w_c=2e^{i\phi}$, $\rho=-e^{-i\phi}$, $\rho^k=1$. Funkcja $P=\mathcal P+i\pi\lambda$ jest jak w [LVII](ALFA_LVII.md), z gałęzią od dodatniej półosi do $w_c$. Z (45.4), dodając $2(\lambda-1)/w$ do pochodnej funkcji $J$ z XLV, otrzymujemy na stałym małym dysku przy $w_c$
$$
 P'(w)=2/w+2\varepsilon\log(1+2/w)+o(\varepsilon).
\tag{64.1}
$$
Istotnie $2(\sqrt{1+2ds+s^2}-s-d)=O(h)$, $R\to2$, $2(\lambda-1)=2+4\varepsilon-2h$ i $-\varepsilon R(1+d)=-4\varepsilon+o(\varepsilon)$. Wszystko jest holomorficzne na większym dysku, więc ta sama dokładność dotyczy ustalonej liczby pochodnych.

Niech $W(x)$ blisko $w_c$ spełnia $P'(W)+x=0$, a $D_0(x)=P(W)+xW$. Jak w LVII, $W=-2/x+O(\varepsilon)$, $D_0'=W$. Kładziemy
$$
 Y(z)=(1+z/L)^{1/k},\quad x(z)=\frac{\rho Y(z)-\theta}{1-\theta},\quad
 F(z)=D_0(x(z))-\varepsilon e^z .
$$
Dla ograniczonego $z$ mamy $x_z=\varepsilon\rho Y^{1-k}$, $F'/\varepsilon=\rho W Y^{1-k}-e^z$. Istnieje jedno bliskie rozwiązanie $F'=0$ przy $\log2+i\pi$. Dla niego
$$
 z_*=\log2+i\pi+O(\varepsilon),\quad F''(z_*)=2\varepsilon+O(\varepsilon^2),\quad
 x_*=x(z_*),\quad w_*=W(x_*),\quad F_*=F(z_*).
$$
Piszemy $x_*=-r_*e^{-i\psi_*}$, zatem
$$
 r_*=1+(1+\cos\phi)\theta+\varepsilon\log2+O(\varepsilon^2),\qquad
 \psi_*=\phi-\pi\varepsilon-\theta\sin\phi+O(\varepsilon^2).
\tag{64.2}
$$
Rozwinięcia działają też na $\theta=O(\varepsilon)$, ze stałą zależną od szerokości zakresu. Przy $hB/\varepsilon\to H$ blisko $H_k$ mamy wtedy
$$
 \Re F_*=\varepsilon(H_k-H)-2(1+\cos\phi)\theta+o(\varepsilon).
\tag{64.3}
$$
Wystarczy podstawić $w_c$ z błędem $O(\varepsilon^2)$ przy stacjonarności, użyć (56.5) i $\Re(w_c x_*)=-2r_*+O(\varepsilon^2)$, $-\Re e^{z_*}=2+O(\varepsilon)$. Do (64.3) nie potrzeba dominacji tego obrotu.

## 2. Maksimum na drodze zmiennej kątowej

Na małym stałym otoczeniu $\phi$ ustawiamy $r_b=r_*$ w (56.2), odbijamy symetrycznie i interpolujemy jak w LVII §1 do $r_0$. W obszarze interpolacji nie ma kierunku pierwiastka i $r_*\ge r_0-O(\varepsilon^2)$. Zatem wystarcza (63.5) z kosztem $o(\varepsilon)$ zamiast $2\varepsilon$. W części centralnej promienia przesuwamy odcinek w $w$ do $W(x_b)$ w sposób z LVII §1. Wystarcza przesunięcie $O(\varepsilon)$, bo $-2/x_b=2e^{i\psi}/r_*$. Na końcach odcinka pozostaje stała strata, a $P''(W)e^{2i\psi}=-1/2+O(\varepsilon)$.

Pozostaje maksymalizacja
$$
 M(\psi)=\Re D_0(-r_*e^{-i\psi})-\varepsilon\Re e^{z(\psi)},\qquad
 z(\psi)=L\left[(\theta-(1-\theta)r_*e^{-i\psi})^k-1\right].
$$
Z (64.1), $x_b'=-i x_b$ i $W x_b=-W P'(W)$ mamy w małym stałym otoczeniu
$$
 \frac{d}{d\psi}\Re D_0(x_b)
 =\varepsilon J'(\psi)+o(\varepsilon),\qquad
 J'(\psi)=-4\sin\psi\log(2\cos(\psi/2))+2\psi\cos\psi .
\tag{64.4}
$$
W rzeczy samej $W=2e^{i\psi}+O(\varepsilon)$ i $\Re(i W P'(W))$ daje wskazany znak. Dla $s=\psi-\phi$ w tym otoczeniu
$$
 \Re z(\phi+s)\le\Re z(\phi)+O(\theta |s|/\varepsilon)-c s^2/\varepsilon .
$$
Wynika to z pierwszej pochodnej $O(L\theta)$ przy $s=0$ i drugiej $\le-cL$, bo przy zerowym czasie występuje $\cos(ks)$. Dla $|s|/\varepsilon\to\infty$ tracimy zatem względem $M(\psi_*)$ przynajmniej
$$
 c'\min(s^2,\varepsilon)-O(\varepsilon |s|+\varepsilon^2).
$$
Użyliśmy $\Re z(\psi_*)=\Re z(\phi)+O(\varepsilon)$, $\Im z_*=\pi+O(\varepsilon)$. Przy $s^2\ge\varepsilon$ zmniejszamy stałe otoczenie, w drugiej części $|s|/\varepsilon\to\infty$ wystarcza bez zmiany. To daje ubytek $\gtrsim\varepsilon^2$ poza dostatecznie dużym stałym zakresem $|s|\le C\varepsilon$, przez sprzeczność z ciągiem $|s|/\varepsilon\to\infty$.

W tym ostatnim zakresie połóżmy $s=\varepsilon u$. Jednostajnie w $C^2$ dla ograniczonych $u$ mamy
$$
 \Im z=-u+o(1),\qquad
 \Re z(\phi+\varepsilon u)-\Re z(\phi)
       =-\tfrac{k}{2}\varepsilon u^2+o(\varepsilon).
$$
Drugi wzór wykorzystuje $\theta=o(\varepsilon)$. Po odjęciu stałego składnika $\Re D_0(x_b(\phi))$ i podzieleniu przez $\varepsilon$ granicą jest $-2\cos u$. Każde maksimum lokalne przy $u_n=(2n+1)\pi$ leży w $u_n+o(1)$. W nim $\sin(\Im z)=O(\varepsilon)$, bo pochodna po $u$ pierwszego składnika w $M$ wynosi $O(\varepsilon^2)$, $(\Re z)'=O(\varepsilon)$ i $(\Im z)'\to-1$. Wartość w tym maksimum wynosi więc
$$
 M_n=\Re D_0(x_b(\phi))+\varepsilon e^{\Re z(\phi)}
       +\varepsilon^2\big[J'(\phi)u_n-k u_n^2\big]+o(\varepsilon^2).
\tag{64.5}
$$
Można powiększyć $C$ do wielokrotności $2\pi$, aby nie rozcinać otoczeń maksimów.

Dla parzystego $k$ wygrywają oba obroty $u=\pm\pi$, będące sprzężeniami. Dla nieparzystego $k$, $0<\phi\le\pi/3$, mamy $-2k\pi<J'(\phi)<0$ przez (64.4) i LVI §4. Wygrywa jednoznacznie $u=-\pi$, czyli $z_*$, gdyż wierzchołek paraboli w (64.5) leży w $(-\pi,0)$. Przewaga nad $+\pi$ wynosi $-2\pi J'(\phi)\varepsilon^2+o(\varepsilon^2)$. W otoczeniu $-\phi$ wygrywa sprzężenie. Stała nie jest jednostajna przy $k\to\infty$. W obu przypadkach zostają dokładnie dwa maksima, w $\pm\psi_*$, bo tam zeruje się cała pochodna zespolona. W ich otoczeniach ubytek jest co najmniej $c(\psi\mp\psi_*)^2/\varepsilon$.

## 3. Masy i iloraz wyznaczników

Bierzemy okna z LVII §3 o szerokościach $q^{-1/2}\log^2 q$ oraz $\sqrt{\varepsilon/q}\log^2 q$. Przy $q\Re F_*\le C\log q$ reszta ma wariację $O_N(q^{-N})$ dla każdego $N$, bo $q\varepsilon^2\gg\log^4 q$. W notacji (57.3) przyjmujemy
$$
 C_w=-e^{2i\psi_*}P''(w_*),\quad C_\psi=-\varepsilon F''(z_*) z'(\psi_*)^2,\qquad
 A_*=\frac{e^{i\psi_*}(-i x_*)e^{\nu z_*}}{i\sqrt{2\pi}\sqrt{C_w}\sqrt{C_\psi}} .
$$
Pierwiastki mają dodatnie części rzeczywiste. $C_w\to1/2$, $C_\psi\to2$, $A_*\to 2^\nu e^{i\pi\nu}/\sqrt{2\pi}$, więc nie gubimy fazy wielomianu. Jak w LVII §3
$$
 \mu_*(1)=q^{-1/2}(-1)^p e^{qF_*} A_*
        (1+O(q^{-1/2+o(1)})),\qquad
 \|\mu_*\|_{\rm TV}=O(q^{-1/2} e^{q\Re F_*}).
\tag{64.6}
$$
Dokładność względna wynika z reszty $O(q^{-1/2}\varepsilon^{-1/2}\log^6q)$, zmiany amplitudy $O((q\varepsilon)^{-1/2}\log^2 q)$ oraz (63.4). Współrzędna $w$ zmienia się o $O(q^{-1/2}\log^2 q)$, więc różnice wierszy i kolumn można liczyć po cięciwach stałych dysków.

Niech $D_*=A_*K_*(w_*,w_*)$, $Z=(-1)^p q^{-1/2}D_*e^{qF_*}$. Mamy $|\log|D_*||=O(B)$ przez argument obwodu z LVIII §1 przeniesiony do $w_c$ oraz $|ig'(w_*)|\asymp b$ w (20.3). Gdy $|Z|\le q^{o(1)}$, wariacja okien jest także $q^{o(1)}$. Zastosowanie XVIII §3 i LXIII §1 do (64.6) daje
$$
 \frac{\det M}{\det M^\circ}=1+2\Re Z+(1-\beta^2)|Z|^2+O(q^{-1/5+o(1)}),\qquad
 1-\beta^2=\frac{(d_+-d_-)^2}{(d_++d_-)^2}.
\tag{64.7}
$$
Tu $d_\pm=|w_*-(a\pm ib)|$. Błąd zastąpienia mas i zmiany jądra na oknach jest $O(q^{-1/2+o(1)})$ przed błędem modelu. Z $d_-^2-d_+^2=4b\Im w_*$ i $d_\pm\asymp1$ otrzymujemy $1-\beta^2=O(b^2)$, a dla parzystego $k$ nawet $O(b^2\varepsilon^2)$. Ta ostatnia dokładność pozwoli w [LXV](ALFA_LXV.md) użyć rosnącego modułu w pobliżu zera cosinusa.
