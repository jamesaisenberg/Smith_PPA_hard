from pathlib import Path
import re,subprocess
d=Path(__file__).resolve().parent
for name,sub,film,at in [('proof','Captions','construction',208),('example','Worked-example','worked-example',398)]:
 s=(d/(sub+'.srt')).read_text()
 (d/(name+'.vtt')).write_text('WEBVTT\n\n'+re.sub(r'(?<=\d\d:\d\d:\d\d),(?=\d\d\d)', '.',s))
 subprocess.run(['ffmpeg','-v','error','-ss',str(at),'-threads','1','-i',str(d/('SMITH-'+film+'.mp4')),'-frames:v','1','-vf','scale=1024:-2','-q:v','3','-y',str(d/(name+'.jpg'))],check=True)
