import Direct300.Schedule

namespace Direct300.S7989

def slice : Slice := ⟨27563739798, 27567035053, 93010686137, 93022330085, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205954 := by decide +kernel

def plan : Schedule 27563739798 27567035053 93010686137 93022330085 :=
  .leaf slice bounds.1

end Direct300.S7989
