# Alfa LX · jeden punkt maksymalny dla każdego wykładnika poniżej połowy

17 grudnia 2026 · [Punkt 2](STATUS.md#kolejnosc) · [Stała](ALFA_XLIV.md) · [Test wielomianowy](check_alfa_lx_lxii.py) · [Zastosowanie](ALFA_LXI.md)

**Lemat skalarny.** Dla $0<k<1/2$ funkcja $R(v,0)$ z [LII (52.2)](ALFA_LII.md) ma na $v>0$ dokładnie jeden punkt krytyczny $v_k$. Jest to maksimum i $R_{vv}(v_k,0)<0$. Zatem w LII.1 można zacząć od $\theta=0$ i wziąć cały mały przedział czasów. Ta część ma dowód elementarny, niezależny od oszacowań macierzowych.

## 1. Znak drugiej pochodnej licznika

Niech $P=\pi/2$, $d=1-k$, $x=1-\tanh v$, $l=\cosh v$, $H=l\arccos(\tanh v)$ i $N=H-P l x^d$. Wtedy $R(v,0)=N(v)/v$, $N(0)=0$, $H''=H-\tanh v$. Pochodna logarytmiczna $l x^d$ wynosi $k\tanh v-d$. Różniczkując jeszcze raz i podstawiając $x$ otrzymujemy

$$
\frac{N''(v)}{l}=g(x)=
 2\int_0^x\sqrt{t(2-t)}\,dt
 -P x^d\big((1-2k)^2+4kd x-kd x^2\big).
\tag{60.1}
$$

W pierwszym wyrazie użyto $\arccos(1-x)-(1-x)\sqrt{x(2-x)}$. Mamy $g(0)=0$, $g(1)=P k d>0$. Dla $a=1/2+k$ kładziemy

$$
h(x)=x^{1-d}g'(x)=2x^a\sqrt{2-x}-Pd\,Q(x),\qquad
Q(x)=(1-2k)^2+4k(d+1)x-k(d+2)x^2 .
$$

Pokażemy $h+(1-x)h'>0$ dla $0<x<1$. Wówczas $h/(1-x)$ jest ściśle rosnąca. Ponieważ $h(0)<0$ i $h(1)=2-P(1-k^3)>0$, funkcja $g$ najpierw ściśle maleje, potem ściśle rośnie. Ma dokładnie jedno zero w $(0,1)$.

## 2. Certyfikat wielomianowy

Wyłączamy $2x^{a-1}\sqrt{2-x}$ z pierwszych członów $h+(1-x)h'$. Mnożnik to
$U=x+(1-x)(a-x/(4-2x))>0$. Dodatnie są również $Q,Q'$ w otwartym przedziale. Przez styczną dla potęgi wypukłej, cięciwę dla pierwiastka i $\pi<22/7$ mamy

$$
(4-2x)(h+(1-x)h')\ge
W(x,k)=(4-2x)\left[
 2(1+(1-a)(1-x))(1+2(1-x)/5)\,U
 -\frac{11}7d(Q+(1-x)Q')\right].
$$

Po podstawieniu $x=t/(1+t)$, $k=u/(2(1+u))$ współczynniki wielomianu
$420(1+t)^4(1+u)^3 W$ przy $t^i u^j$ są następujące. Wiersze odpowiadają $i=0,\ldots,4$, kolumny $j=0,\ldots,3$.

$$
\begin{pmatrix}
888&1056&912&744\\
2688&5568&5604&3384\\
3072&8496&8676&4572\\
1632&4896&4896&2457\\
360&1080&1080&525
\end{pmatrix}.
\tag{60.2}
$$

Wszystkie liczby są dodatnie. To skończona tożsamość w $\mathbb Q[t,u]$, którą [skrypt](check_alfa_lx_lxii.py) odtwarza z $Q$ i $U$.

## 3. Maksimum i ruch parametru

Przy wzroście $v$ zmienna $x$ maleje. Zatem $N''$ najpierw jest dodatnia, potem ujemna. Funkcja $vN'-N$ zaczyna w zerze, ma pochodną $vN''$ i dąży do $-1$ przez $H=1+O(e^{-2v})$, $lx^d=O(e^{-(1-2k)v})$ i odpowiednie osłony pochodnych. Stąd dokładnie jedno zero dodatnie. W nim $R_{vv}=N''/v<0$. Ponadto $\mathcal C(k)=R(v_k,0)>\max(0,Pd-1)$, przez ścisły wzrost na początku i dodatnią wartość dla dużych $v$.

Przez [LII §1](ALFA_LII.md) maksymalizatory przy małym $\theta\ge0$ pozostają na jednym zwartym przedziale. Jedyność przy zerze i twierdzenie o funkcji uwikłanej dają jedną analityczną gałąź $v(\theta)$. Na niej $v'=-R_{v\theta}/R_{vv}<0$ przez ścisły znak mieszany z LII. W szczególności

$$
X(\theta)=1-\tanh v(\theta),\quad
\sigma(\theta)=1-(\theta+(1-\theta)X(\theta))^k,\qquad
\sigma_k=\sigma(0)\in(0,1),\quad \sigma'(0)<0 .
\tag{60.3}
$$

Także $C_\theta=R(v(\theta),\theta)$ ma ściśle ujemną pochodną. Parametr $\sigma_k$ określa skalę potrzebnych wartości $a_j/a_1$ w [LXI](ALFA_LXI.md). Malejąca $\sigma$ pozwala trafić w zadany składnik przez zmianę czasu. W [LXII](ALFA_LXII.md) jedyność daje ścisłą stratę przy braku składnika.
