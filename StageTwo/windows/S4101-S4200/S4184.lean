import Direct300.Schedule

namespace Direct300.S4184

def slice : Slice := ⟨14866718692, 14870108500, 48705260425, 48716905434, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 211863 := by decide +kernel

def plan : Schedule 14866718692 14870108500 48705260425 48716905434 :=
  .leaf slice bounds.1

end Direct300.S4184
