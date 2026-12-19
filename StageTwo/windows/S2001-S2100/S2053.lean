import Direct300.Schedule

namespace Direct300.S2053

def slice : Slice := ⟨7540736177, 7544236032, 23889745331, 23901390342, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 218741 := by decide +kernel

def plan : Schedule 7540736177 7544236032 23889745331 23901390342 :=
  .leaf slice bounds.1

end Direct300.S2053
