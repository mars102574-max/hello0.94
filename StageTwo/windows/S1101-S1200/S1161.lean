import Direct300.Schedule

namespace Direct300.S1161

def slice : Slice := ⟨4381634831, 4385223941, 13502827234, 13514459206, 11631972⟩

theorem bounds : slice.Valid ∧ slice.pages = 224320 := by decide +kernel

def plan : Schedule 4381634831 4385223941 13502827234 13514459206 :=
  .leaf slice bounds.1

end Direct300.S1161
