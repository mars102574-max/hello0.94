import Direct300.Schedule

namespace Direct300.S2782

def slice : Slice := ⟨10073767229, 10077219272, 32378957205, 32390602216, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 215753 := by decide +kernel

def plan : Schedule 10073767229 10077219272 32378957205 32390602216 :=
  .leaf slice bounds.1

end Direct300.S2782
