import Direct300.Schedule

namespace Direct300.S8544

def slice : Slice := ⟨29389944820, 29393230582, 99473078058, 99484722008, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205361 := by decide +kernel

def plan : Schedule 29389944820 29393230582 99473078058 99484722008 :=
  .leaf slice bounds.1

end Direct300.S8544
