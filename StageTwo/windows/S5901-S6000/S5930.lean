import Direct300.Schedule

namespace Direct300.S5930

def slice : Slice := ⟨20737112512, 20740450549, 69035794312, 69047438258, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 208628 := by decide +kernel

def plan : Schedule 20737112512 20740450549 69035794312 69047438258 :=
  .leaf slice bounds.1

end Direct300.S5930
