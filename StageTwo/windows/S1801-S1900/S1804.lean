import Direct300.Schedule

namespace Direct300.S1804

def slice : Slice := ⟨6666740520, 6670261115, 20990137983, 21001782994, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 220038 := by decide +kernel

def plan : Schedule 6666740520 6670261115 20990137983 21001782994 :=
  .leaf slice bounds.1

end Direct300.S1804
