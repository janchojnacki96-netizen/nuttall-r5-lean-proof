from prognoza import predict
import sys
extra=int(sys.argv[1]) if len(sys.argv)>1 else 55
print('Model only. No evaluation of the true integration order.')
print('log10(r), center-rounded, j, y, slack')
for k in (40,80,120,160,240):
    z=predict(10**k,extra)
    print(k,z['center']-z['rounded'],z['j'],z['y'],z['slack'],flush=True)
