import Direct300.Schedule

namespace Direct300.S4336

def slice : Slice := ⟨15381563957, 15384948428, 50475301856, 50486946867, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 211530 := by decide +kernel

def plan : Schedule 15381563957 15384948428 50475301856 50486946867 :=
  .leaf slice bounds.1

end Direct300.S4336
