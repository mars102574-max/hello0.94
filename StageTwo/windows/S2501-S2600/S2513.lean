import Direct300.Schedule

namespace Direct300.S2513

def slice : Slice := ⟨9143066304, 9146534205, 29246449668, 29258094680, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 216744 := by decide +kernel

def plan : Schedule 9143066304 9146534205 29246449668 29258094680 :=
  .leaf slice bounds.1

end Direct300.S2513
