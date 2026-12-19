import Direct300.Schedule

namespace Direct300.S8833

def slice : Slice := ⟨30338851671, 30342132751, 102838179434, 102849823386, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 205068 := by decide +kernel

def plan : Schedule 30338851671 30342132751 102838179434 102849823386 :=
  .leaf slice bounds.1

end Direct300.S8833
