import Direct300.Schedule

namespace Direct300.S8347

def slice : Slice := ⟨28742325285, 28745614338, 97179220026, 97190863974, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205566 := by decide +kernel

def plan : Schedule 28742325285 28745614338 97179220026 97190863974 :=
  .leaf slice bounds.1

end Direct300.S8347
