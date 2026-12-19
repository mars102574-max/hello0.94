import Direct300.Schedule

namespace Direct300.S9047

def slice : Slice := ⟨31040643154, 31043920872, 105329984608, 105341628558, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204858 := by decide +kernel

def plan : Schedule 31040643154 31043920872 105329984608 105341628558 :=
  .leaf slice bounds.1

end Direct300.S9047
