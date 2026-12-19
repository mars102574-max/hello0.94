import Direct300.Schedule

namespace Direct300.S4573

def slice : Slice := ⟨16182676711, 16186052945, 53234954966, 53246598914, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 211015 := by decide +kernel

def plan : Schedule 16182676711 16186052945 53234954966 53246598914 :=
  .leaf slice bounds.1

end Direct300.S4573
