import Direct300.Schedule

namespace Direct300.S7846

def slice : Slice := ⟨27092334416, 27095632234, 91345601371, 91357245322, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206114 := by decide +kernel

def plan : Schedule 27092334416 27095632234 91345601371 91357245322 :=
  .leaf slice bounds.1

end Direct300.S7846
