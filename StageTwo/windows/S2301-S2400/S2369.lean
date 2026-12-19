import Direct300.Schedule

namespace Direct300.S2369

def slice : Slice := ⟨8643023921, 8646501088, 27569568312, 27581213319, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 217323 := by decide +kernel

def plan : Schedule 8643023921 8646501088 27569568312 27581213319 :=
  .leaf slice bounds.1

end Direct300.S2369
