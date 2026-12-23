from pathlib import Path
import re
files = [Path('Tripod.lean'), *sorted(Path('Tripod').glob('*.lean'))]
with open('AuditAll.lean','w') as out:
    print('module\n',file=out)
    for f in files:
        print("import",str(f.with_suffix('')).replace('/','.'),file=out)
    for f in files:
        names = re.findall(r'^(?:@\[simp\] )?theorem ([\w.]+)', f.read_text(),re.M)
        print(f,len(names))
        print('\n--',f,file=out)
        for name in names:
            print('#print axioms Tripod.'+name,file=out)
