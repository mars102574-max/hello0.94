import Direct300.Schedule

namespace Direct300.S6815

def slice : Slice := ⟨23682167389, 23685485325, 79340689534, 79352333483, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207371 := by decide +kernel

def plan : Schedule 23682167389 23685485325 79340689534 79352333483 :=
  .leaf slice bounds.1

end Direct300.S6815
