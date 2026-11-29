package fixture

import (
    "encoding/json"
    "os"
    "reflect"
    "testing"
)

func TestPublishedInput(t *testing.T) {
    read := func(path string) []byte {
        t.Helper()
        data, err := os.ReadFile(path)
        if err != nil { t.Fatal(err) }
        return data
    }

    var fixture struct {
        Cases []struct {
            ID string `json:"id"`
            Input any `json:"input"`
        } `json:"cases"`
    }
    if err := json.Unmarshal(read("fixture.json"), &fixture); err != nil { t.Fatal(err) }
    if len(read("task/PROMPT.txt")) == 0 { t.Fatal("empty problem statement") }
    if len(fixture.Cases) != 2 || fixture.Cases[0].ID != "reference" || fixture.Cases[1].ID != "boundary" {
        t.Fatal("the case IDs do not match")
    }
    for i, raw := range []string{"{\"blocks\": [\"head\", \"loop\", \"emit\"], \"certified\": [\"head\", \"loop\", \"emit\"], \"back\": [1, 1]}", "{\"blocks\": [\"head\", \"loop\", \"emit\"], \"certified\": [\"head\", \"emit\"], \"back\": [1, 1]}"} {
        var expected any
        if err := json.Unmarshal([]byte(raw), &expected); err != nil { t.Fatal(err) }
        if !reflect.DeepEqual(fixture.Cases[i].Input, expected) { t.Fatalf("input %d differs", i) }
    }
    if reflect.DeepEqual(fixture.Cases[0].Input, fixture.Cases[1].Input) { t.Fatal("boundary case is not distinct") }
}
