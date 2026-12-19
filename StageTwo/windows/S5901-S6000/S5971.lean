import Direct300.Schedule

namespace Direct300.S5971

def slice : Slice := ⟨20873952012, 20877289049, 69513196235, 69524840186, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208565 := by decide +kernel

def plan : Schedule 20873952012 20877289049 69513196235 69524840186 :=
  .leaf slice bounds.1

end Direct300.S5971
