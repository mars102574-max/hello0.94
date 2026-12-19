import Direct300.Schedule

namespace Direct300.S9393

def slice : Slice := ⟨32173820724, 32177093186, 109358791101, 109370435053, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 204529 := by decide +kernel

def plan : Schedule 32173820724 32177093186 109358791101 109370435053 :=
  .leaf slice bounds.1

end Direct300.S9393
