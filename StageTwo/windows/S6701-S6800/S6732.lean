import Direct300.Schedule

namespace Direct300.S6732

def slice : Slice := ⟨23406704881, 23410024578, 78374241734, 78385885682, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207482 := by decide +kernel

def plan : Schedule 23406704881 23410024578 78374241734 78385885682 :=
  .leaf slice bounds.1

end Direct300.S6732
