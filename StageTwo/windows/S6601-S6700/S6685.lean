import Direct300.Schedule

namespace Direct300.S6685

def slice : Slice := ⟨23250654945, 23253975651, 77826976110, 77838620062, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 207545 := by decide +kernel

def plan : Schedule 23250654945 23253975651 77826976110 77838620062 :=
  .leaf slice bounds.1

end Direct300.S6685
