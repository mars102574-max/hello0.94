import Direct300.Schedule

namespace Direct300.S2096

def slice : Slice := ⟨7691160300, 7694656852, 24390480737, 24402125746, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 218535 := by decide +kernel

def plan : Schedule 7691160300 7694656852 24390480737 24402125746 :=
  .leaf slice bounds.1

end Direct300.S2096
