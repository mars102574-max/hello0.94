import Direct300.Schedule

namespace Direct300.S2498

def slice : Slice := ⟨9091040303, 9094509141, 29071774527, 29083419536, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 216803 := by decide +kernel

def plan : Schedule 9091040303 9094509141 29071774527 29083419536 :=
  .leaf slice bounds.1

end Direct300.S2498
