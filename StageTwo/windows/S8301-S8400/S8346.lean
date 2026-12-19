import Direct300.Schedule

namespace Direct300.S8346

def slice : Slice := ⟨28739036215, 28742325285, 97167576076, 97179220026, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205567 := by decide +kernel

def plan : Schedule 28739036215 28742325285 97167576076 97179220026 :=
  .leaf slice bounds.1

end Direct300.S8346
