import Direct300.Schedule

namespace Direct300.S1268

def slice : Slice := ⟨4765173679, 4768752072, 14748412930, 14760057939, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 223650 := by decide +kernel

def plan : Schedule 4765173679 4768752072 14748412930 14760057939 :=
  .leaf slice bounds.1

end Direct300.S1268
