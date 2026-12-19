import Direct300.Schedule

namespace Direct300.S9074

def slice : Slice := ⟨31129136108, 31132413408, 105644371242, 105656015191, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204832 := by decide +kernel

def plan : Schedule 31129136108 31132413408 105644371242 105656015191 :=
  .leaf slice bounds.1

end Direct300.S9074
