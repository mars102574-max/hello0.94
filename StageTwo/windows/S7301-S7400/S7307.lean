import Direct300.Schedule

namespace Direct300.S7307

def slice : Slice := ⟨25312109765, 25315417717, 85069512640, 85081156592, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 206747 := by decide +kernel

def plan : Schedule 25312109765 25315417717 85069512640 85081156592 :=
  .leaf slice bounds.1

end Direct300.S7307
