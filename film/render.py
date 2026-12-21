"""Low-memory streaming renderer. Each chapter is independently reproducible."""
from paint import *
import subprocess as sp,sys,time
def sample():
 for i,scene in enumerate(scenes,1):
  for j in range(4):
   a=frame(i,j,.6,.5)
   o=cairo.ImageSurface(cairo.FORMAT_RGB24,768,432);ct=cairo.Context(o);ct.scale(.4,.4);ct.set_source_surface(a,0,0);ct.paint();o.write_to_png(str(D/'previews'/f'{i:02d}{j}.png'))
if '--preview' in sys.argv:sample();exit()
T=json.loads((D/'timing.json').read_text())
for i,scene in enumerate(scenes,1):
 if len(sys.argv)>1 and str(i) not in sys.argv[1:]:continue
 start=time.time()
 tmp=D/'segments'/f'{i:02d}.working.mp4';final=D/'segments'/f'{i:02d}.mp4'
 p=sp.Popen(['ffmpeg','-nostdin','-loglevel','error','-y','-threads','1','-filter_threads','1','-f','rawvideo','-s','1920x1080','-r',str(FPS),'-pixel_format','bgr0','-i','-','-an','-c:v','libx264','-threads','2','-preset','veryfast','-crf','15' if example else '18','-g',str(4*FPS),'-tune','animation','-pix_fmt','yuv420p','-video_track_timescale','24000',str(tmp)],stdin=sp.PIPE)
 prev=None
 for _,j,a,b in [v for v in T if v[0]==i]:
  for n in range(a,b):
   u=(n-a)/(b-a)
   q=u if example and i==7 and j==0 else ease(min(1,u*1.15))
   moving=tags[i-1] in ('problem','darts','member','hole','cuts','sharing','phase','ring','decode','recap','public','root','finish','open','framed','visit')
   if n==a or n-a<7 or (n-a)%6==0 or (moving and (example or (n-a)%2==0)):
    pic=frame(i,j,q,(i-1+(j+u)/4)/len(scenes))
    if n-a<6 and prev is not None:
     ct=cairo.Context(pic);ct.set_source_surface(prev,0,0);ct.paint_with_alpha(1-ease((n-a+1)/6));pic.flush()
    buf=pic.get_data()
   p.stdin.write(buf)
  prev=pic
 p.stdin.close()
 if p.wait():raise RuntimeError(i)
 tmp.replace(final);print(i,scene[0],round(time.time()-start,1),flush=True)
