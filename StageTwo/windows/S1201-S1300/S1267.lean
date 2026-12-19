import Direct300.Schedule

namespace Direct300.S1267

def slice : Slice := ⟨4761595155, 4765173679, 14736767921, 14748412930, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 223658 := by decide +kernel

def plan : Schedule 4761595155 4765173679 14736767921 14748412930 :=
  .leaf slice bounds.1

end Direct300.S1267
